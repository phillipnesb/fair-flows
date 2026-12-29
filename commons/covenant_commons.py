"""Covenant Commons: small deterministic tools that apply the rules of the Lean library to shared
things. Pure Python 3 standard library, whole numbers only. Beside each tool stands the theorem
or design formula (F1 to F10 of docs/HANDBOOK.md) that it follows. The programs are not proved,
they are tested in tests.py.

  fair_shares      divide a shared budget: everyone ends at S div n or one more
                   (Abstract.sweep_reaches_profile)
  Pool             a mutual-aid pool: sharing that respects a minimum, a reserve against shocks,
                   a checksum and a ledger that can be replayed (F1, F2, F6, F9)
  Microgrid        battery sharing over lines that lose part of what is sent; sharing never takes
                   a home below its reserve (Commons.lossy_ledger, lossy_floor, lossy_pair_descent)
  Steward          a commons with an ecosystem share that no trade can lower
                   (Commons.protected_never_decreases)
  largest_floor    the greatest floor a reserve pays in full (Reserve.largest_kept_floor)
  spread           for a good that can be copied: one holder at the floor is enough, nothing is
                   paid (Reserve.spread_floor_iff)
  shortfall, levy, fund   what it costs to lift everyone to a floor, and who pays: a levy in
                   proportion to what each holds above the floor, then an outside backstop
                   (Reserve.levy_le_excess, fund_floor, fund_ledger, backstopDraw_le)
  reserve_needed, minimal_sanction, max_final_gap   the design formulas F6, F7, F5

These are for study. They model the arithmetic only: real energy systems, pools and commons add
physics, law and people that are not modelled here.

Command line:  python3 covenant_commons.py shares 100 ana ben chi   (divide 100 among three)
"""
import hashlib, json, sys


def half_gap(x, y):
    return (x - y) // 2 if y + 2 <= x else 0


def amount(floor, x, y):
    """The guarded amount: min(max(x - floor, 0), half_gap(x, y))."""
    return min(max(x - floor, 0), half_gap(x, y))


def settle(floor, holdings, pairs, deliver=None, on_move=None, limit=10 ** 6):
    """Apply guarded moves along `pairs` until nothing moves. `deliver(t)` models a lossy link
    (default: lossless); a move that would deliver nothing is not made. Returns (sweeps, lost)."""
    lost = sweeps = 0
    while sweeps < limit:
        moved = 0
        for u, v in pairs:
            t = amount(floor, holdings[u], holdings[v])
            if u == v or t == 0:
                continue
            d = t if deliver is None else min(deliver(t), t)
            if d == 0:
                continue
            holdings[u] -= t
            holdings[v] += d
            lost += t - d
            moved += 1
            if on_move:
                on_move(u, v, t, d)
        if not moved:
            return sweeps, lost
        sweeps += 1
    raise RuntimeError('did not settle')


def fair_shares(total, names):
    """Divide `total` whole units among `names` by sharing until settled. Everyone gets
    total div n or one more, and exactly total mod n people get the extra unit. The order of
    the names decides who; the same names in the same order give the same result."""
    names = list(names)
    if not names or total < 0 or len(set(names)) != len(names):
        raise ValueError('need distinct names and a non-negative total')
    h = {n: 0 for n in names}
    h[names[0]] = total
    pairs = [(a, b) for a in names for b in names if a != b]
    settle(0, h, pairs)
    q = total // len(names)
    assert sum(h.values()) == total and all(v in (q, q + 1) for v in h.values())
    return h


# --- funding the floor (Part IX) -------------------------------------------------------------
def shortfall(floor, holdings):
    """What the accounts lack in total: the sum of (floor - x) over accounts below the floor."""
    return sum(max(floor - x, 0) for x in holdings.values())


def largest_floor(holdings, reserve):
    """The greatest floor a reserve pays in full, with no levy and no sharing. A promise too
    large for the reserve can be restated at this size and kept (Reserve.largest_kept_floor).
    With no accounts every floor is kept and None is returned."""
    if reserve < 0:
        raise ValueError('need a non-negative reserve')
    if not holdings:
        return None
    c = min(holdings.values()) + reserve          # no kept floor is above this (kept_floor_le)
    while shortfall(c, holdings) > reserve:
        c -= 1
    return c


def levy(floor, holdings):
    """Each account's payment: its share of min(shortfall, excess), in proportion to what it
    holds above the floor, rounded down. Accounts at or below the floor pay nothing."""
    need = shortfall(floor, holdings)
    excess = sum(max(x - floor, 0) for x in holdings.values())
    if excess == 0:
        return {k: 0 for k in holdings}
    return {k: max(x - floor, 0) * min(need, excess) // excess for k, x in holdings.items()}


def fund(floor, holdings):
    """One funding round. Payers pay the levy; everyone below the floor is lifted to it; an
    outside backstop pays what the levy did not cover. Returns (new holdings, backstop draw).
    The draw is at most max(shortfall - excess, 0) plus one unit of rounding per account. The
    rounding can be the whole of it: with 100 accounts 1,000 above the floor and one 99 below,
    every levy rounds down to 0 and the backstop pays all 99."""
    pay = levy(floor, holdings)
    after = {k: max(x - pay[k], floor) for k, x in holdings.items()}
    return after, shortfall(floor, holdings) - sum(pay.values())


def spread(holdings, source):
    """For a good that can be copied (a message, a method, a proof): everyone copies from
    `source`. Each account ends with the larger of its own and the source's; the source keeps
    what it had and nothing is paid (Reserve.spread_floor_iff)."""
    top = holdings[source]
    return {k: max(x, top) for k, x in holdings.items()}


# --- design formulas -------------------------------------------------------------------------
def reserve_needed(worst_shock, worst_harm, events=1):
    """F6: a reserve that covers `events` worst cases, of worst shock + worst harm each. The
    shocks it absorbs use it up, so after that many it must be refilled. (The Lean theorem,
    mutualAidShockStep_eq_of_resilience, is about a buffer that is full again at every move.)"""
    return events * (worst_shock + worst_harm)


def minimal_sanction(temptation, benefit, rounds_left):
    """F7: the smallest penalty at which defecting once gains nothing, if it ends cooperation for
    the `rounds_left` rounds that remain. If it is above 0, the two choices then pay the same."""
    return max(temptation - rounds_left * benefit, 0)


def diameter(nodes, links):
    adj = {n: set() for n in nodes}
    for a, b in links:
        adj[a].add(b); adj[b].add(a)
    best = 0
    for s in nodes:
        dist = {s: 0}; frontier = [s]
        while frontier:
            nxt = []
            for a in frontier:
                for b in sorted(adj[a]):
                    if b not in dist:
                        dist[b] = dist[a] + 1; nxt.append(b)
            frontier = nxt
        if len(dist) < len(adj):
            return None                       # not connected
        best = max(best, max(dist.values()))
    return best


def max_final_gap(nodes, links):
    """F5: when lossless two-way sharing has settled, the gap between any two holders is at most
    the diameter of the sharing network, if everyone started at or above the floor. None if the
    network is not connected."""
    return diameter(nodes, links)


# --- ledger ----------------------------------------------------------------------------------
class Ledger:
    """A list of entries, each hashed with the one before. `verify` recomputes the last hash,
    `head`, and so finds a changed entry, unless `head` was changed to match: keep a copy of
    `head` somewhere else and compare."""

    def __init__(self, label):
        self.entries = []
        self.head = hashlib.sha256(label.encode()).hexdigest()
        self.label = label

    def add(self, **entry):
        data = json.dumps(entry, sort_keys=True, separators=(',', ':'))
        self.head = hashlib.sha256((self.head + data).encode()).hexdigest()
        self.entries.append(entry)

    def verify(self):
        h = hashlib.sha256(self.label.encode()).hexdigest()
        for e in self.entries:
            h = hashlib.sha256((h + json.dumps(e, sort_keys=True, separators=(',', ':'))).encode()).hexdigest()
        return h == self.head


class Pool:
    """A mutual-aid pool. Members hold whole units. `floor` is a minimum that sharing respects;
    it does not protect a member from a shock.
    `share()` moves units from those with more to those with less by the guarded move.
    `shock(member, size)` is a loss. The reserve pays it as far as it can, and is spent by doing
    so; the member pays the rest as far as it can, and can end below the floor."""

    def __init__(self, members, floor, reserve, worst_shock, worst_harm=0, width=32):
        self.floor, self.width = floor, width
        self.h = dict(members)
        self.reserve = reserve
        self.worst_case = reserve_needed(worst_shock, worst_harm)
        self.ledger = Ledger('covenant-pool-v1')
        self.ledger.add(kind='open', members=sorted(self.h.items()), reserve=reserve, floor=floor)

    @property
    def reserve_ok(self):
        """F6: does the reserve, as it stands now, cover one more worst case?"""
        return self.reserve >= self.worst_case

    def checksum(self):
        """F9: the sum of all accounts and the reserve, modulo 2^width. For values below 2^width
        it changes if exactly one of them is altered. Units moved between them do not show."""
        return (sum(self.h.values()) + self.reserve) % (1 << self.width)

    def energy(self):
        vals = list(self.h.values()); S = sum(vals)
        return sum(v * v for v in vals) - S * S // len(vals)

    def share(self):
        """Share until nothing moves. Returns the drop in `energy`, checked against F2."""
        names = sorted(self.h)
        pairs = [(a, b) for a in names for b in names if a != b]
        e0 = self.energy(); diss = [0]

        def rec(u, v, t, d):
            diss[0] += 2 * t * (self.h[u] + t - (self.h[v] - d) - t)      # 2t(x - y - t), pre-move x, y
            self.ledger.add(kind='move', giver=u, receiver=v, amount=t)
        settle(self.floor, self.h, pairs, on_move=rec)
        assert self.energy() + diss[0] == e0                               # F2: exact balance
        return diss[0]

    def shock(self, member, size):
        """Returns what the member lost: what the reserve did not pay, or all it had if less."""
        covered = min(size, self.reserve)
        self.reserve -= covered
        uncovered = min(size - covered, self.h[member])
        self.h[member] -= uncovered
        self.ledger.add(kind='shock', member=member, size=size, covered=covered, uncovered=uncovered)
        return uncovered

    def audit(self):
        """Is every unit accounted for? The ledger's hash must be right, and its entries, replayed
        from the opening one, must end at the holdings and the reserve there are now."""
        if not self.ledger.verify():
            return False
        opening, *rest = self.ledger.entries
        h, reserve = dict(opening['members']), opening['reserve']
        for e in rest:
            if e['kind'] == 'move':
                h[e['giver']] -= e['amount']
                h[e['receiver']] += e['amount']
            else:
                h[e['member']] -= e['uncovered']
                reserve -= e['covered']
        return (h, reserve) == (self.h, self.reserve)


class Microgrid:
    """Homes with batteries (whole units of energy) joined by lines. A line delivers
    t - t // loss_div of what is sent (loss_div=None: lossless). Sharing never takes a home
    below `reserve`. It settles, but much of the total can be lost on the way."""

    def __init__(self, charge, lines, reserve, loss_div=None):
        self.h = dict(charge)
        self.pairs = sorted(lines) + sorted((b, a) for a, b in lines)
        self.reserve, self.loss_div = reserve, loss_div
        self.nodes, self.lines = sorted(charge), list(lines)
        self.lost = 0
        self.total0 = sum(self.h.values())

    def balance(self):
        deliver = None if self.loss_div is None else (lambda t: t - t // self.loss_div)
        sweeps, lost = settle(self.reserve, self.h, self.pairs, deliver=deliver)
        self.lost += lost
        assert sum(self.h.values()) + self.lost == self.total0             # Commons.lossy_ledger
        return sweeps


class Steward:
    """A commons (say, a river) with users and an ecosystem share. `trade` refuses the ecosystem
    as a giver, so no sequence of trades can lower its share (Commons.protected_never_decreases).
    Users may give to it."""

    ECO = '~ecosystem'

    def __init__(self, users, ecosystem_share, floor=0):
        self.h = dict(users); self.h[self.ECO] = ecosystem_share
        self.floor = floor
        self.eco0 = ecosystem_share

    def trade(self, pairs):
        if any(u == self.ECO for u, _ in pairs):
            raise ValueError('the ecosystem share cannot be drawn on')
        settle(self.floor, self.h, list(pairs))
        assert self.h[self.ECO] >= self.eco0
        return dict(self.h)


if __name__ == '__main__':
    if len(sys.argv) >= 4 and sys.argv[1] == 'shares':
        for name, units in fair_shares(int(sys.argv[2]), sys.argv[3:]).items():
            print(f'{name}\t{units}')
    else:
        print(__doc__)
