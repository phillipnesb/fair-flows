#!/usr/bin/env python3
"""Compares docs/Covenant-Relay.md with the recorded simulation, and draws its picture.

    python3 sim/relay_check.py [folder]               folder with relay_results.json; default: the folder of this file
    python3 sim/relay_check.py [folder] --published   instead runs the relay beside plain spray and wait (15 seconds)

Every number written in digits on the page must be accounted for, or the check fails. Either it is worked out here, from
the results, the rule or the time-on-air formula, and the page must say it as it is written here; or it is in BY_HAND: it
comes from a source or a setting, and only a reader can check it. Numbers in words are checked only where listed here.
The picture is docs/figures/relay_airtime.png; it is drawn if matplotlib is installed. Exit status 0: nothing is wrong."""
import importlib.util, json, math, os, random, re, sys
from functools import lru_cache

HERE = os.path.dirname(os.path.abspath(__file__))
ROOT = os.path.dirname(HERE)
PAGE = os.path.join(ROOT, 'docs', 'Covenant-Relay.md')
PICTURE = os.path.join(ROOT, 'docs', 'figures', 'relay_airtime.png')
WAYS = {'flood3': 'five tries in five minutes', 'every30': 'every 30 minutes, six hours',
        'every15': 'every 15 minutes, six hours', 'every5': 'every 5 minutes, six hours', 'relay': 'relay, six hours'}
WORD = 'zero one two three four five six seven eight nine ten eleven twelve thirteen'.split()

BY_HAND = """30 November 2026; rewritten in December 2026
published by Spyropoulos, Psounis and Raghavendra in 2005
Basu and Krishnan showed in 2007
after Vahdat and Becker, 2000
spray and wait wrote in 2008
walk at 1.0 to 1.5 metres a second
if message 5 arrives directly while message 4 is still being carried, message 4 would be refused
starts again at 0 when it is full. Compared as in RFC 1982
22 of the 32 bits
spreading factor 11, 250 kHz, coding rate 4/5, a preamble of 16 symbols
The headers are 16 bytes for Meshtastic and 3 for the relay
(869.4 to 869.65 MHz) a device may send for 10% of an hour
The limit of 400 milliseconds
Under the same rule (47 CFR 15.247)
at least 500 kHz, and LongFast uses 250. In Meshtastic's firmware 2.8, still in testing
Numbers that start again at 0
used here were read on 28 December 2026
IEEE/ACM Transactions on Networking 16, 77 (2008). Definition 4.1 is the published rule, Theorem 4.1
is from 2005
(2007), Lemmas 3.5 to 3.7
protocol RAPID (Theorem 1(a))
Theorem 1(a). A first version of the paper is from 2007
networks] (2000)
AN1200.13 (2013)
[firmware 2.8]
[RFC 1982], serial number arithmetic (1996)
[47 CFR 15.247]""".split('\n')


def give(x, y):
    """The rule: what a device with x copies hands to one with y. The library writes min(x - 1, half the gap); the
    first part never matters, because half of x, rounded down, is at most x - 1."""
    return max(x - y, 0) // 2


@lru_cache(None)
def longest_run(held):
    """The most hand-overs that can follow, in any order, when these copies are held and all other devices have none."""
    best = 0
    for i, x in enumerate(held):
        for y in {0, *held[:i], *held[i + 1:]}:
            if give(x, y):
                rest = list(held[:i] + held[i + 1:])
                if y: rest.remove(y)
                best = max(best, 1 + longest_run(tuple(sorted(rest + [x - give(x, y), y + give(x, y)]))))
    return best


def meet_in_turn(copies, others):
    """What everybody holds, at first and after each meeting, when the sender meets `others` devices in turn."""
    held = [copies] + [0] * others
    rows = [list(held)]
    for i in range(1, others + 1):
        t = give(held[0], 0)
        held[0] -= t; held[i] += t
        rows.append(list(held))
    return rows


def time_on_air(size, sf=11, khz=250, cr=1, preamble=16):
    """Milliseconds, from Semtech AN1200.13, section 4: header and checksum on, no low data rate optimisation."""
    symbols = 8 + max(math.ceil((8 * size - 4 * sf + 28 + 16) / (4 * sf)) * (cr + 4), 0)
    return (preamble + 4.25 + symbols) * 2 ** sf / khz


def percent(x): return '100%' if x == 1 else f'{100 * x:.1f}%'


def expected(res):
    """(tables, sentences) that the page must contain."""
    rows, par, L = res['rows'], res['params'], res['params']['copies']
    first, k = rows[0], (L - 1).bit_length()                    # k is the least with L <= 2^k
    total, carried = sum(r['messages'] for r in rows), sum(r['carried'] for r in rows)
    n, km = [str(r['n']) for r in rows], par['area_m'] / 1000
    air = {size: time_on_air(size) for size in (19, 83, 219)}

    def span(numbers, show='{:.1f}'.format):                    # '93.8 to 100%'
        return show(min(numbers)).rstrip('%') + ' to ' + show(max(numbers))
    whole = '{:.0f}'.format
    each = lambda way, key: [r[way][key] for r in rows]
    against = lambda way: [a / b for a, b in zip(each(way, 'tx_per_msg'), each('relay', 'tx_per_msg'))]

    # what the words of the page take for granted
    assert par['ttl_steps'] * par['step_s'] == 6 * 3600 and par['step_s'] == 60, 'six hours, in steps of a minute'
    assert len(rows) == 4 and len({r['messages'] for r in rows}) == 1, 'four groups, with as many messages each'
    assert all(r['relay']['delivery'] == 1 for r in rows), 'the relay delivered all messages'
    assert all(r['violations'] == 0 for r in rows), 'the rules held for every carried message'
    assert all(abs(ms - res['time_on_air_ms'][str(size)]) < 0.06 for size, ms in air.items()), 'time on air'
    in_turn, many = meet_in_turn(L, k + 1), meet_in_turn(1000, 11)
    for held in (in_turn[-1], many[-1]):
        assert held[-1] == 0 < min(held[:-1]), 'the last device met gets nothing, the others have copies'

    tables = [
        [['The sender has met', 'Sender', *'ABCD']] +
        [[', '.join('ABCD'[:i]) or 'nobody', *map(str, held)] for i, held in enumerate(in_turn)],
        [['Way of sending'] + [f'{x} devices' for x in n]] +
        [[name] + [f'{percent(r[w]["delivery"])} / {r[w]["tx_per_msg"]:.1f}' for r in rows] for w, name in WAYS.items()],
        [['Way of sending'] + [f'{x} devices' for x in n]] +
        [[name] + [f'{r[w]["median_latency_min"]} / {r[w]["p90_latency_min"]}' for r in rows]
         for w, name in WAYS.items() if w != 'flood3'],
        [['Frame', 'Bytes', 'Time on air']] +
        [[what, str(size), f'{ms:,.0f} ms'] for (size, ms), what in zip(air.items(), (
            'the headers alone', 'with a message of 64 bytes', 'with a message of 200 bytes'))]]
    sentences = [
        f'a fixed number of copies instead, {L} in the examples here',
        f'with {L} copies at most {L * (L - 1) // 2} meetings move anything',
        f'With {L} copies, {WORD[k + 2]} meetings among {WORD[k + 3]} devices can be enough',
        f'Among {WORD[L + 2]} devices, every rule that keeps to {L} copies',
        f'In one run of {total:,} messages, the relay delivered all of them within six hours',
        f'Every 15 minutes, it delivered {span(each("every15", "delivery"), percent)}, depending on the number of '
        f'devices, with {span(against("every15"))} times as many transmissions as the relay; every 5 minutes, '
        f'{span(each("every5", "delivery"), percent)}, with {span(against("every5"))} times as many',
        'a device with four copies stores the message once, and with it the number 4',
        f'the sender starts with {L} copies and meets {WORD[k + 1]} devices',
        f'with {L} copies up to {longest_run((L,))} instead of up to {L - 1}',
        f'For {L} copies that is {L * (L - 1) // 2}. The true maximum is {longest_run((L,))};',
        f'That is {WORD[k + 2]} meetings among {WORD[k + 3]} devices. More copies help little: with 1,000 copies, '
        f'{WORD[len(many)]} meetings among {WORD[len(many) + 1]} devices are enough',
        f'For {L} copies that is {WORD[L + 2]} devices and {WORD[L + 1]} meetings.',
        f'For {L} copies and 99 others that is {L} in {99 + 1}.',
        f'For {L} copies that is {WORD[L + 1]} devices.',
        f'in a square of {km:.0f} by {km:.0f} kilometres',
        f'when they are within {par["range_m"] / 1000} kilometres',
        f'There were four groups, of {", ".join(n[:-1])} and {n[-1]} devices, with {first["messages"]} messages each',
        'a flood every 5, 15 or 30 minutes for six hours',
        f'If it does not arrive, {L} copies are carried for up to six hours',
        'five tries in the model deliver {}, {}, {} and {}%'.format(*(f'{100 * x:.1f}' for x in each('flood7', 'delivery'))),
        f'deliver {span(each("every30", "delivery"), percent)} of the messages; five tries deliver '
        f'{span(each("flood3", "delivery"), percent)}.',
        f'the relay sends {span(each("relay", "tx_per_msg"))} frames per message, a flood every five minutes '
        f'{span(each("every5", "tx_per_msg"))}.',
        f'set the relay\'s 100% against {span([100 * x for x in each("flood3", "delivery")], whole)}% for '
        f'flooding',
        f'it sends {span([100 / x for x in against("every5")], whole)}% of the frames of a flood every 5 '
        f'minutes, and {span([100 / x for x in against("every15")], whole)}% of those of a flood every 15 minutes',
        f'A flood every 30 minutes can be cheaper than the relay ({first["every30"]["tx_per_msg"]:.1f} frames against '
        f'{first["relay"]["tx_per_msg"]:.1f} with {n[0]} devices), but then {percent(first["every30"]["delivery"])} arrive',
        f'with {n[0]} devices, half of the relay\'s messages took {first["relay"]["median_latency_min"]} minutes or more, '
        f'and one in ten {first["relay"]["p90_latency_min"]} or more',
        f'{total - carried:,} of the {total:,} messages arrived with the first flood',
        f'The other {carried:,} were carried',
        f'there were always {L} copies, every holder kept one, and no message needed more than '
        f'{max(r["max_handoffs"] for r in rows)} hand-overs',
        f'the {first["messages"]} messages of a group share four walks',
        f'over {km * km:.0f} square kilometres',
        f'enough for {360000 // air[83]:.0f} frames of the second kind']
    return tables, sentences


def check(res):
    """What is wrong with the page, as a list of lines."""
    with open(PAGE, encoding='utf-8') as f: text = f.read()
    tables, sentences = expected(res)
    wrong = []
    for block in re.findall(r'(?:^\|.*\n)+', text, re.M):
        cells = [[c.strip() for c in line.strip().strip('|').split('|')] for line in block.splitlines()]
        if cells[:1] + cells[2:] in tables:
            tables.remove(cells[:1] + cells[2:])
            text = text.replace(block, '')
    wrong += [f'the page has no such table: {t}' for t in tables]

    def plain(s):                       # without addresses, program text, formulas, numbers of sections and line breaks
        s = re.sub(r'\]\([^)]*\)|`[^`]*`|\$[^$]*\$|^## \d\.|^>', lambda m: ']' if m[0][0] == ']' else '', s, flags=re.M)
        return ' '.join(re.sub(r'\b(sections?)\s+\d(\s+and\s+\d)?', r'\1', s).split())
    text = left = plain(text)
    for s in sentences + BY_HAND:
        if plain(s) not in text: wrong.append(f'the page does not say: {s}')
        left = left.replace(plain(s), ' ')
    return wrong + [f'not accounted for: {m[0]!r} in "...{left[max(m.start() - 45, 0):m.end() + 25]}..."'
                    for m in re.finditer(r'\d[\d.,/]*', left)]


def names_not_here():
    """Lean names on the page that this copy of the library does not have."""
    with open(PAGE, encoding='utf-8') as f: names = set(re.findall(r'`((?:Relay|Timetable)\.\w+)`', f.read()))
    source = ''
    for folder, _, files in os.walk(os.path.join(ROOT, 'CosmicCovenant')):
        for name in files:
            with open(os.path.join(folder, name), encoding='utf-8') as f: source += f.read()
    return sorted(n for n in names if not re.search(rf'^theorem {n.split(".")[1]}\b', source, re.M))


def draw(rows):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    ink, soft, hair, base = '#191919', '#666666', '#e7e7e7', '#c2c2c2'
    looks = {'relay': ('relay', '#f47230', 'o'), 'every5': ('flood every 5 min', '#1757ac', 's'),
             'every15': ('every 15 min', '#338ced', 'D'), 'every30': ('every 30 min', '#84b9f3', '^'),
             'flood3': ('five tries, then stop', '#8a8a8a', 'X')}
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 10, 'text.color': ink, 'axes.labelcolor': soft,
                         'xtick.color': soft, 'ytick.color': soft, 'axes.edgecolor': base})
    fig, axes = plt.subplots(1, 2, figsize=(7.2, 3.1))
    end = len(rows) - 1
    for ax, key, factor, title in zip(axes, ('delivery', 'tx_per_msg'), (100, 1),
                                      ('Messages delivered, %', 'Frames per message')):
        for way, (label, colour, mark) in looks.items():
            main = way == 'relay'
            ax.plot(range(len(rows)), [factor * r[way][key] for r in rows], color=colour, marker=mark, label=label,
                    lw=2.6 if main else 1.8, ms=8.5 if main else 7, mec='white', mew=1.2, clip_on=False,
                    zorder=4 if main else 3, solid_capstyle='round')
        ax.set_title(title, loc='left', fontsize=11, color=ink, pad=10)
        ax.set_xticks(range(len(rows)), [r['n'] for r in rows])
        ax.set_xlabel('devices in the group')
        ax.set_xlim(-0.12, end + 0.5)
        ax.grid(axis='y', color=hair, lw=0.8); ax.set_axisbelow(True); ax.tick_params(length=0)
        for side in ('top', 'right', 'left'): ax.spines[side].set_visible(False)
        for way in ('flood3', 'relay') if key == 'delivery' else ('every5', 'relay'):
            value = factor * rows[end][way][key]
            ax.annotate('100' if value == 100 else f'{value:.1f}', (end, value), (9, 0), textcoords='offset points',
                        va='center', color=ink)
    axes[0].set_ylim(0, 104); axes[1].set_ylim(0, 83); axes[1].set_yticks(range(0, 81, 20))
    fig.legend(*axes[0].get_legend_handles_labels(), loc='upper center', ncol=5, frameon=False, fontsize=9.5,
               handlelength=1.6, columnspacing=1.3, handletextpad=0.5, labelcolor=ink)
    fig.tight_layout(rect=(0, 0, 1, 0.92), w_pad=2)
    os.makedirs(os.path.dirname(PICTURE), exist_ok=True)
    fig.savefig(PICTURE, dpi=200, facecolor='white', metadata={'Software': None})


def beside_the_published_rule(folder):
    """The relay's rule and plain binary spray and wait, which gives only to a device that has no copy, over the same
    walks and messages. The page quotes no number from here."""
    sys.dont_write_bytecode = True                              # leave nothing behind in that folder
    spec = importlib.util.spec_from_file_location('relay_sim', os.path.join(folder, 'relay_sim.py'))
    sim = importlib.util.module_from_spec(spec); spec.loader.exec_module(sim)
    rng = random.Random(sim.SEED)
    for n in (10, 20, 40, 80):
        out = {'relay': [], 'published': []}
        for walk in range(4):
            contacts = sim.trace(n, sim.TTL + 400, rng)
            for message in range(150):
                t0, (src, dst), seed = rng.randrange(0, 395), rng.sample(range(n), 2), rng.random()
                arrived, first_flood = sim.flood(contacts[t0], src, dst, 3)
                for rule, done in out.items():
                    delay, frames, held = 0 if arrived else None, first_flood, {src: sim.COPIES}
                    shuffle = random.Random(seed).shuffle
                    for t in () if arrived else range(t0 + 1, t0 + sim.TTL + 1):
                        if delay is None and any(dst in contacts[t][h] for h in held): delay = t - t0; frames += 1
                        pairs = [(u, v) for u in list(held) for v in contacts[t][u] if v != dst]; shuffle(pairs)
                        for u, v in pairs:
                            y = held.get(v, 0); moved = give(held[u], y) if rule == 'relay' or not y else 0
                            if moved: held[u] -= moved; held[v] = y + moved; frames += 1
                    done.append((delay, frames))
        for rule, done in out.items():
            delays = sorted(d for d, _ in done if d is not None)
            print(f'{n:3} devices, {rule:9}: {percent(len(delays) / len(done)):>5} delivered, '
                  f'{sum(f for _, f in done) / len(done):5.2f} frames per message; half took at least '
                  f'{delays[len(delays) // 2]:2} minutes, one in ten at least {delays[int(0.9 * len(delays))]:3}')


if __name__ == '__main__':
    given = [a for a in sys.argv[1:] if not a.startswith('--')]
    folder = given[0] if given else HERE
    if '--published' in sys.argv: sys.exit(beside_the_published_rule(folder))
    with open(os.path.join(folder, 'relay_results.json'), encoding='utf-8') as f: results = json.load(f)
    if 'every5' not in results['rows'][0]: sys.exit('these results are from an older simulation: run sim/relay_sim.py')
    problems = check(results)
    print('\n'.join(problems) or 'every number on the page is accounted for')
    absent = names_not_here()
    if absent: print('Lean names that this copy of the library does not have:', ', '.join(absent))
    try: draw(results['rows']); print('drawn:', os.path.relpath(PICTURE, ROOT))
    except ImportError: print('matplotlib is not installed: the picture was not drawn')
    sys.exit(bool(problems))
