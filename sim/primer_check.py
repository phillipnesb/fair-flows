#!/usr/bin/env python3
"""Compare docs/Fair-Flows-primer.md with the recorded simulations, and draw its two figures.

    python3 sim/primer_check.py [FOLDER]

FOLDER holds results.json and the simulate.py that wrote it (default: the folder of this file). Every
phrase of the page that quotes a simulated number is put together again here from those two files, and
the page has to contain it word for word. In section 4 the test also runs the other way: a digit that
none of these phrases accounts for is an error. If anything is wrong, the exit status is 1.
The figures go to docs/figures/. They need matplotlib; without it only the page is checked."""
import importlib.util, json, os, re, sys
from collections import Counter

HERE = os.path.dirname(os.path.abspath(__file__))
FOLDER = sys.argv[1] if len(sys.argv) > 1 else HERE
PAGE = os.path.join(HERE, '..', 'docs', 'Fair-Flows-primer.md')
FIGURES = os.path.join(HERE, '..', 'docs', 'figures')

# What the page says about the set-up, and the lines of simulate.py that make it so.
SET_UP = {
    'The amounts start between 10 and 1,010 and the floor is 10.':
        ['c = 10\n', 'f = [c + rng.randrange(0, 1001) for _ in range(n)]'],
    'each possible link is there with probability $3/n$;': ['if rng.random() < 3.0 / n]'],
    'amounts up to 200, checked against F4.': ['f0 = [rng.randrange(0, 201) for _ in range(n)]'],
    'means of 10 random starts with amounts from 0 to 1,000, floor 0.':
        ['for trial in range(10):\n', 'pairs = mk(n); c = 0\n', ' f = [rng.randrange(0, 1001) for _ in range(n)]'],
}

# Digits in section 4 that are not simulated numbers.
OTHER = [r'F\d', r'Figure \d', r'\$2 \\sum t\^2\$', r'\$E_0(/2)?\$', r'\$2t\^2 \+ 2t\$',
         r'\$t/\(t\+1\)\$', r'when \$t\$ is 1\b']


def load(folder):
    """The recorded results, and the program that made them: as text, and as a module."""
    with open(os.path.join(folder, 'results.json')) as f:
        results = json.load(f)
    path = os.path.join(folder, 'simulate.py')
    with open(path, encoding='utf-8') as f:
        source = f.read()
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location('simulate', path)
    program = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(program)                       # defines its functions, runs nothing
    return results, source, program


def span(values):
    """'5 to 9', or '1' if all the values are 1."""
    a, b = min(values), max(values)
    return f'{a}' if a == b else f'{a} to {b}'


def about(x):
    """Three significant digits: 113,971 becomes 114,000."""
    return f'{float(f"{x:.3g}"):,.0f}'


def phrases(results, program):
    """What the page has to say, word for word."""
    s1, s2, s8 = results['s1'], results['s2'], results['s8']
    assert results['s1_violations'] == results['s2_violations'] == 0
    yield 'No check failed.'

    def runs(*shapes):
        return [r for r in s1 if r['top'] in shapes]

    def used3(r):                                          # percent of the limit in F3
        return 100 * 2 * r['traf'] / r['E0']

    def used4(r):                                          # percent of the limit in F4
        return 100 * r['prod'] / (r['E0'] // 2)

    # the runs
    shapes = ['complete', 'star', 'random', 'grid', 'ring']
    assert set(r['top'] for r in s1) == set(shapes)
    a, b, n = sorted(set(r['n'] for r in s1))
    (each,) = set(Counter((r['top'], r['n']) for r in s1).values())
    yield (f'has {len(s1)} runs: {each} random starts on each of five shapes of network, with {a}, {b} and '
           f'{n} accounts.')
    a, b = sorted(set(r['n'] for r in s2))
    yield f'has {len(s2)} runs of single moves on complete networks with {a} and {b} accounts and'

    # the table
    yield f'| {n} accounts, {each} runs each |'
    for shape, name in zip(shapes, ['Complete', 'Star', 'Random', 'Grid, 8 by 8', 'Ring']):
        rs = [r for r in runs(shape) if r['n'] == n]
        yield (f"| {name} | {span([r['D'] for r in rs])} | {span([r['spread'] for r in rs])} | "
               f"{span([r['sweeps'] for r in rs])} | {min(map(used3, rs)):.1f} to {max(map(used3, rs)):.1f}% | "
               f"{max(map(used4, rs)):.2f}% |")

    # the gap against the diameter
    met = [r['top'] for r in s1 if r['spread'] == r['D']]
    assert set(r['D'] for r in runs('complete')) == {1} and set(r['D'] for r in runs('star')) == {2}
    yield (f"{len(met)} of the {len(s1)} runs ended with a gap equal to the diameter, but "
           f"{met.count('complete') + met.count('star')} of these were on complete networks and stars, whose "
           'diameter is 1 or 2.')
    below = [r['D'] - r['spread'] for r in runs('ring', 'grid')]
    yield (f'Of the {len(below)} runs on rings and grids, {sum(k <= 1 for k in below)} ended within one unit '
           f'of the diameter, and the furthest ended {max(below)} below it.')
    yield f'with {each} runs in each row.'

    # F3 and F4
    yield (f'Over all {len(s1)} runs, $2 \\sum t^2$ came to between {min(map(used3, s1)):.1f}% and '
           f'{max(map(used3, s1)):.1f}% of $E_0$.')
    yield f'Repeated sweeps made at most {max(map(used4, s1)):.2f}% of the moves that F4 allows.'
    a, b = [max(100 * r['ratio'] for r in s2 if r['mode'] == mode) for mode in ('random', 'adversarial')]
    yield (f'moves in random order made at most {a:.1f}%, and an order that always takes the smallest move at '
           f'most {b:.1f}%.')

    # sweeps, and pairs looked at
    big = max(r['n'] for r in s8)
    ring, complete = len(program.ring(big)), len(program.complete(big))
    mean = {(r['order'], r['top']): r['mean_sweeps'] for r in s8 if r['n'] == big}
    yield (f"With {big} accounts and a shuffled list, a ring needed about {mean['shuffled', 'ring']:.0f} sweeps "
           f"and a complete network {mean['shuffled', 'complete']:g}.")
    yield f'one sweep looks at {ring:,} pairs on the ring and at {complete:,} on the complete network.'
    a, b = ring * mean['shuffled', 'ring'], complete * mean['shuffled', 'complete']
    yield f'Counted in pairs, that is about {about(a)} against {about(b)}.'
    a, b = ring * mean['lexicographic', 'ring'], complete * mean['lexicographic', 'complete']
    assert a < b
    yield f'it was about {about(a)} against {about(b)}, and the ring did better.'
    yield f"at most {max(r['n'] for r in s1 + s2 + s8)} accounts."

    # outside section 4: F10, and the second open question
    cost = {r['base']: r['cost'] for r in results['s7']}
    assert cost[2] == cost[4]
    yield (f'For $2^{{64}}$ numbers, base 3 costs {cost[3]}, bases 2 and 4 cost {cost[2]}, and base 10 costs '
           f'{cost[10]}.')
    assert all(r['max_sweeps'] == 1 for r in s8
               if r['order'] == 'shuffled' and r['top'] == 'complete' and r['n'] in (64, 128))
    yield ('On complete networks with 64 and with 128 accounts, one sweep of a shuffled list was enough in all '
           '10 runs of either size.')


def check(results, source, program):
    """The number of phrases compared, and a list of what is wrong."""
    with open(PAGE, encoding='utf-8') as f:
        page = ' '.join(f.read().split())
    section = page[page.index('## 4. ') + 6:page.index('## 5. ')]
    wrong = [f'simulate.py no longer says {line.strip()!r}, but the page says: {phrase}'
             for phrase, lines in SET_UP.items() for line in lines if line not in source]
    wanted = list(SET_UP) + list(phrases(results, program))
    for phrase in wanted:
        if phrase not in page:
            wrong.append(f'not in the page: {phrase}')
        section = section.replace(phrase, ' ')
    for pattern in OTHER:
        section = re.sub(pattern, ' ', section)
    for m in re.finditer(r'\d[\d.,]*', section):
        wrong.append('no phrase accounts for this number in section 4: '
                     f'...{section[max(0, m.start() - 40):m.end() + 20]}...')
    return len(wanted), wrong


INK, INK2, GRID, AXIS = '#191919', '#666666', '#e7e7e7', '#c2c2c2'


def tidy(ax, axis):
    ax.grid(axis=axis, color=GRID, lw=0.8)
    ax.set_axisbelow(True)
    ax.tick_params(length=0)
    for side in ('top', 'right', 'left'):
        ax.spines[side].set_visible(False)


def draw_gap(plt, results):
    """Figure 1: the gap of every run, on a bar that ends at the diameter."""
    bar = dict(height=0.62, color='#b6d5f8', linewidth=0, zorder=2)
    dot = dict(color='#2370cd', edgecolor='white', linewidth=0.9, zorder=3)
    end = dict(color=INK, lw=1.6, solid_capstyle='butt', zorder=4)
    fig, ax = plt.subplots(figsize=(6.9, 3.7))
    y, ticks, names = 0.0, [], []
    for shape in ('complete', 'star', 'grid', 'ring'):
        for n in (16, 36, 64):
            rs = [r for r in results['s1'] if r['top'] == shape and r['n'] == n]
            gaps, (D,) = Counter(r['spread'] for r in rs), set(r['D'] for r in rs)
            ax.barh(y, D, **bar)
            ax.scatter(list(gaps), [y] * len(gaps), s=[8 + 6 * k for k in gaps.values()], **dot)
            ax.plot([D, D], [y - 0.43, y + 0.43], **end)
            ticks.append(y)
            names.append(f'{shape.capitalize()}, {n} accounts')
            y += 1
        y += 0.5
    ax.set_yticks(ticks, names, color=INK)
    ax.invert_yaxis()
    ax.set_xlim(-0.7, 32.8)
    ax.set_xticks(range(0, 33, 4))
    ax.set_xlabel('Largest amount minus smallest, when settled')
    tidy(ax, 'x')
    # the key, in the empty corner
    said = dict(va='center', color=INK2, linespacing=1.35, bbox=dict(facecolor='white', edgecolor='none', pad=2.5))
    ax.barh(0.6, 3, left=12.5, **bar)
    ax.plot([15.5, 15.5], [0.17, 1.03], **end)
    ax.text(16.6, 0.6, 'The bar ends at the diameter.\nF5 allows no larger gap.', **said)
    for x, k, label in ((13.1, 1, '1 run'), (18.1, 5, '5 runs'), (23.9, 20, '20 runs')):
        ax.text(x + 0.9, 3.0, label, **said)
        ax.scatter([x], [3.0], s=8 + 6 * k, **dot)
    fig.tight_layout()
    return fig


def draw_speed(plt, results, program):
    """Figure 2: sweeps, and pairs looked at, until settled."""
    from matplotlib.ticker import FuncFormatter, NullLocator
    colour = {'ring': '#257de0', 'complete': '#f47230'}
    schedule = {'ring': program.ring, 'complete': program.complete}
    fig, axes = plt.subplots(1, 2, figsize=(6.9, 3.35))
    for shape in colour:
        for order, name in (('shuffled', 'list shuffled once'), ('lexicographic', 'list in number order')):
            rs = [r for r in results['s8'] if r['top'] == shape and r['order'] == order]
            sizes, sweeps = [r['n'] for r in rs], [r['mean_sweeps'] for r in rs]
            looked = [k * len(schedule[shape](n)) for n, k in zip(sizes, sweeps)]
            style = dict(color=colour[shape], lw=2, marker='o', ms=6, mew=1.6, clip_on=False, zorder=3)
            if order == 'lexicographic':
                style.update(ls=(0, (4, 2.4)), mfc='white')
            axes[0].plot(sizes, sweeps, label=f'{shape.capitalize()}, {name}', **style)
            axes[1].plot(sizes, looked, **style)
    for ax, title, limits in zip(axes, ('Sweeps until settled', 'Pairs looked at until settled'),
                                 ((0.75, 1300), (75, 650000))):
        ax.set_xscale('log', base=2)
        ax.set_yscale('log')
        ax.set_ylim(*limits)
        ax.set_xticks([8, 16, 32, 64, 128])
        ax.xaxis.set_major_formatter(FuncFormatter(lambda v, _: f'{v:g}'))
        ax.yaxis.set_major_formatter(FuncFormatter(lambda v, _: f'{v:,.0f}'))
        ax.yaxis.set_minor_locator(NullLocator())
        ax.set_xlabel('Accounts')
        ax.set_title(title, loc='left', fontsize=10.5, color=INK)
        tidy(ax, 'y')
    fig.legend(loc='upper center', ncol=2, frameon=False, handlelength=3, columnspacing=2.5, labelcolor=INK)
    fig.tight_layout(rect=(0, 0, 1, 0.86))
    return fig


def draw(results, program):
    import matplotlib
    matplotlib.use('Agg')
    import matplotlib.pyplot as plt
    plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 10, 'text.color': INK,
                         'axes.edgecolor': AXIS, 'axes.linewidth': 0.8, 'axes.labelcolor': INK2,
                         'xtick.color': INK2, 'ytick.color': INK2})
    os.makedirs(FIGURES, exist_ok=True)
    for name, fig in (('primer_gap.png', draw_gap(plt, results)),
                      ('primer_speed.png', draw_speed(plt, results, program))):
        fig.savefig(os.path.join(FIGURES, name), dpi=200, metadata={'Software': None})


if __name__ == '__main__':
    RESULTS, SOURCE, PROGRAM = load(FOLDER)
    COUNT, WRONG = check(RESULTS, SOURCE, PROGRAM)
    if WRONG:
        sys.exit('\n'.join(WRONG))
    print(f'docs/Fair-Flows-primer.md: all {COUNT} phrases with simulated numbers agree with '
          f'{os.path.join(FOLDER, "results.json")}; section 4 has no other number')
    try:
        draw(RESULTS, PROGRAM)
        print('drawn: docs/figures/primer_gap.png, docs/figures/primer_speed.png')
    except ImportError:
        print('figures not drawn: matplotlib is not installed')
