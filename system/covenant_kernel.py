"""Covenant Kernel: a small, deterministic, machine-independent task kernel.

Pure Python 3 standard library; integers only; no wall clock, no randomness, no threads. The same
inputs give the same run on any machine, and every step is appended to a hash-chained log, so two
independent observers can check that they saw the same history.

Model
* A *task* is a Python generator. It asks the kernel for services by yielding a request tuple:
    ('send', cap, message)   put a message in the mailbox the capability names
    ('recv',)                wait for a message in the task's own mailbox -> receives it
    ('spawn', fn, name)      start a child task -> receives its send-capability
    ('give', cap, to_cap)    pass a capability to the owner of to_cap
    ('yield',)               let others run
  Programs written by people and autonomous agents use the same interface.
* A *capability* is an unforgeable token (an object only the kernel creates). A task can only
  send to mailboxes it holds a capability for: there is no ambient authority.
* Every step costs one *credit*. Credits are conserved: spent credits go to the kernel's pool
  account, and at the end of each epoch the pool and the tasks are rebalanced with the guarded
  move (the rule proved in the Lean library). Consequences, proved as
  System.rebalance_conserves / rebalance_floor / rebalance_fair:
    - the total number of credits never changes;
    - rebalancing never pushes an account below the floor;
    - after rebalancing, every account holds floor(S/n) or floor(S/n)+1: no task starves.
"""
import hashlib
import json

POOL = 0                      # account id of the kernel's pool


def half_gap(x, y):
    return (x - y) // 2 if y + 2 <= x else 0


def guarded_move(floor, credits, u, v):
    """The proved move: u gives v min(x - floor, half_gap(x, y)). Returns the amount moved."""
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


class Capability:
    """Unforgeable: tasks cannot construct a valid one, only receive it from the kernel."""
    __slots__ = ('_kernel', '_task')

    def __init__(self, kernel, task):
        self._kernel, self._task = kernel, task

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
        self.caps = {}                 # id -> set of task ids it may send to
        self.waiting = {}              # id -> value to send into the generator next
        self.blocked = set()           # tasks waiting in recv
        self.next_id = 1
        self.epoch = 0
        self.log_hash = hashlib.sha256(b'covenant-kernel-v1').hexdigest()
        self.log = []
        self.taps = []                 # observers: functions called with each log record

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
    def spawn(self, fn, name, parent=None):
        tid = self.next_id
        self.next_id += 1
        cap = Capability(self, tid)
        self.tasks[tid] = fn(cap)
        self.names[tid] = name
        self.mail[tid] = []
        self.caps[tid] = {tid}
        self.credits[tid] = 0
        self.waiting[tid] = None
        if parent is not None:
            self.caps[parent].add(tid)
        self._record('spawn', task=tid, name=name, parent=parent)
        return cap

    def _valid(self, tid, cap):
        return isinstance(cap, Capability) and cap._kernel is self and cap._task in self.caps[tid]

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
        if op == 'send':
            _, cap, msg = req
            if self._valid(tid, cap):
                self.mail[cap._task].append(msg)
                self._record('send', src=tid, dst=cap._task)
            else:
                self._record('denied', task=tid, op='send')
        elif op == 'recv':
            if self.mail[tid]:
                self.waiting[tid] = self.mail[tid].pop(0)
            else:
                self.blocked.add(tid)
        elif op == 'spawn':
            _, fn, name = req
            self.waiting[tid] = self.spawn(fn, name, parent=tid)
        elif op == 'give':
            _, cap, to_cap = req
            if self._valid(tid, cap) and self._valid(tid, to_cap):
                self.caps[to_cap._task].add(cap._task)
                self._record('give', src=tid, dst=to_cap._task, target=cap._task)
            else:
                self._record('denied', task=tid, op='give')
        elif op != 'yield':
            self._record('denied', task=tid, op=str(op))
        return True

    def run_epoch(self):
        """Rebalance credits, then let every task run until it is out of credits or blocked."""
        live = {POOL} | set(self.tasks)
        for tid in list(self.credits):        # return the credits of finished tasks to the pool
            if tid not in live:
                self.credits[POOL] += self.credits.pop(tid)
        sweeps = rebalance(self.floor, self.credits)
        assert sum(self.credits.values()) == self.total          # System.rebalance_conserves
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
        while self.epoch < max_epochs and self.run_epoch():
            if all(t in self.blocked and not self.mail[t] for t in self.tasks):
                break                                             # everyone is waiting: idle
        return self.log_hash
