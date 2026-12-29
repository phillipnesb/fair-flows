"""Covenant Kernel: a small task kernel in plain Python (standard library only). It uses whole
numbers, no clock, no randomness and no threads, so tasks that are themselves deterministic
give the same run, and the same log hash, on every machine.

Model
* A *task* is a Python generator. It asks the kernel for services by yielding a request:
    ('send', cap, message)   put a message in the mailbox the capability names
    ('recv',)                wait for a message in the task's own mailbox -> receives it
    ('spawn', fn, name)      start a child task -> receives its capability, or None if refused
    ('give', cap, to_cap)    let the owner of to_cap use cap (send it the token as a message)
    ('yield',)               let others run
* A *capability* is a token for one mailbox. The kernel makes it, and keeps for each task the
  list of mailboxes that task may send to: its own, its children's, and those it was given.
* A step is one run of a task up to its next request. It costs one *credit*, however long it
  takes, and the credit goes to the pool (account 0). Each epoch starts by rebalancing the pool
  and the tasks with the guarded move. Its floor is the least an account is promised.

What holds. Lean proves the matching facts about the guarded move (Applications.System,
Abstract.sweep_reaches_profile). This program is not proved; tests.py tests it.
* The number of credits never changes.
* A new task is refused unless the total covers the floor, and at least one credit, for every
  account. So an epoch starts with S div n or S div n + 1 credits on each of the n accounts (S is
  the total; the pool counts), and each task runs in it unless it is waiting for a message.
* A request that is unknown, has the wrong number of parts, or uses a capability the task does
  not hold is refused and logged.
* The log lists each spawn, send (who to whom, not what), give, exit, refusal and rebalance, and
  each record is hashed with the one before. Observers whose last hashes agree hold the same log.

Limits. A task that loops without yielding stops the whole kernel, and so does an error in a task
or in starting one. Tasks share one Python process with the kernel, so capabilities catch
mistakes; they do not stop a hostile task. This code has had no security review.
"""
import hashlib
import json

POOL = 0                      # account id of the kernel's pool
REQUESTS = {'send': 3, 'recv': 1, 'spawn': 3, 'give': 3, 'yield': 1}     # request -> tuple length


def half_gap(x, y):
    return (x - y) // 2 if y + 2 <= x else 0


def guarded_move(floor, credits, u, v):
    """u gives v min(max(x - floor, 0), half_gap(x, y)). Returns the amount moved."""
    if u == v:
        return 0
    x, y = credits[u], credits[v]
    t = min(max(x - floor, 0), half_gap(x, y))
    if t:
        credits[u] = x - t
        credits[v] = y + t
    return t


def rebalance(floor, credits):
    """Sweep the complete schedule until nothing moves. Returns the number of sweeps."""
    ids = sorted(credits)
    pairs = [(u, v) for u in ids for v in ids if u != v]
    sweeps = 0
    while True:
        moved = 0
        for u, v in pairs:
            moved += guarded_move(floor, credits, u, v)
        if not moved:
            return sweeps
        sweeps += 1


def label(value):
    """How the log names something a task made up: a string as it is, anything else by its type.
    (str(value) can contain a memory address, which changes from run to run.)"""
    return value if isinstance(value, str) else type(value).__name__


class Capability:
    """A token for one mailbox. The kernel accepts only the very objects it made, so a copy or a
    token that a task makes for itself is refused. The number is for people reading a printout."""
    __slots__ = ('_task',)

    def __init__(self, task):
        self._task = task

    def __repr__(self):
        return f'<cap {self._task}>'


class Kernel:
    def __init__(self, total_credits, floor=0):
        self.floor = floor
        self.credits = {POOL: total_credits}
        self.total = total_credits
        self.tasks = {}                # id -> generator
        self.names = {}
        self.mail = {}                 # id -> list of messages
        self.mailbox = {}              # capability the kernel made -> task id it names
        self.caps = {}                 # id -> set of task ids it may send to
        self.waiting = {}              # id -> value to send into the generator next
        self.blocked = set()           # tasks waiting in recv
        self.next_id = 1
        self.epoch = 0
        self.log_hash = hashlib.sha256(b'covenant-kernel-v1').hexdigest()
        self.log = []
        self.taps = []                 # observers: functions called with each log record
        if floor < 0 or not self._covers(1):
            raise ValueError('the total must cover the floor and one credit for the pool')

    # -- log ---------------------------------------------------------------------------------
    def _record(self, kind, **fields):
        rec = dict(kind=kind, epoch=self.epoch, **fields)
        data = json.dumps(rec, sort_keys=True, separators=(',', ':')).encode()
        self.log_hash = hashlib.sha256(self.log_hash.encode() + data).hexdigest()
        rec['hash'] = self.log_hash
        self.log.append(rec)
        for tap in self.taps:
            tap(rec)

    # -- tasks -------------------------------------------------------------------------------
    def _covers(self, accounts):
        """Does the total cover the floor, and one credit, for this many accounts?"""
        return self.total >= accounts * max(self.floor, 1)

    def _room(self):
        """Can the total carry one more task beside the pool and the tasks there are?"""
        return self._covers(len(self.tasks) + 2)

    def spawn(self, fn, name, parent=None):
        """Start a task. It has no credits until the next rebalance."""
        if not self._room():
            raise ValueError(f'{self.total} credits do not cover {len(self.tasks) + 2} accounts '
                             f'at {max(self.floor, 1)} each')
        tid = self.next_id
        self.next_id += 1
        cap = Capability(tid)
        self.tasks[tid] = fn(cap)
        self.names[tid] = name
        self.mail[tid] = []
        self.mailbox[cap] = tid
        self.caps[tid] = {tid}
        self.credits[tid] = 0
        self.waiting[tid] = None
        if parent is not None:
            self.caps[parent].add(tid)
        self._record('spawn', task=tid, name=label(name), parent=parent)
        return cap

    def _named(self, tid, cap):
        """The task whose mailbox `cap` names, or None unless this kernel made `cap` and `tid`
        may send there."""
        dst = self.mailbox.get(cap) if type(cap) is Capability else None
        return dst if dst in self.caps[tid] else None

    def _step(self, tid):
        if tid in self.blocked:
            if not self.mail[tid]:
                return False
            self.blocked.discard(tid)
            self.waiting[tid] = self.mail[tid].pop(0)
        if self.credits[tid] <= 0:
            return False
        self.credits[tid] -= 1
        self.credits[POOL] += 1
        try:
            req = self.tasks[tid].send(self.waiting[tid])
        except StopIteration:
            self._record('exit', task=tid)
            del self.tasks[tid]
            return True
        self.waiting[tid] = None
        op = req[0] if isinstance(req, tuple) and req else None
        if not isinstance(op, str) or REQUESTS.get(op) != len(req):
            self._record('denied', task=tid, op=label(op))
        elif op == 'send':
            _, cap, msg = req
            dst = self._named(tid, cap)
            if dst is not None:
                self.mail[dst].append(msg)
                self._record('send', src=tid, dst=dst)
            else:
                self._record('denied', task=tid, op='send')
        elif op == 'recv':
            if self.mail[tid]:
                self.waiting[tid] = self.mail[tid].pop(0)
            else:
                self.blocked.add(tid)
        elif op == 'spawn':
            _, fn, name = req
            if self._room():
                self.waiting[tid] = self.spawn(fn, name, parent=tid)
            else:
                self._record('denied', task=tid, op='spawn')
        elif op == 'give':
            _, cap, to_cap = req
            target, dst = self._named(tid, cap), self._named(tid, to_cap)
            if target is not None and dst is not None:
                self.caps[dst].add(target)
                self._record('give', src=tid, dst=dst, target=target)
            else:
                self._record('denied', task=tid, op='give')
        return True

    def run_epoch(self):
        """Rebalance credits, then let every task run until it is out of credits or blocked."""
        live = {POOL} | set(self.tasks)
        for tid in list(self.credits):        # return the credits of finished tasks to the pool
            if tid not in live:
                self.credits[POOL] += self.credits.pop(tid)
        sweeps = rebalance(self.floor, self.credits)
        share = self.total // len(self.credits)
        assert sum(self.credits.values()) == self.total
        assert all(c in (share, share + 1) for c in self.credits.values())
        self._record('rebalance', sweeps=sweeps,
                     credits={str(k): v for k, v in sorted(self.credits.items())})
        progressed = True
        while progressed:
            progressed = False
            for tid in sorted(self.tasks):
                if tid in self.tasks and self._step(tid):
                    progressed = True
        self.epoch += 1
        assert sum(self.credits.values()) == self.total
        return bool(self.tasks)

    def run(self, max_epochs=1000):
        """Run epochs until every task has finished, all of them are waiting for messages, or
        max_epochs is reached. Returns the log hash."""
        while self.epoch < max_epochs and self.run_epoch():
            if all(t in self.blocked and not self.mail[t] for t in self.tasks):
                break                                             # everyone is waiting: idle
        return self.log_hash
