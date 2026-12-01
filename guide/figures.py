#!/usr/bin/env python3
"""Figures for the companion guide, computed with exact integers (report/mirror.py)."""
import os, sys, random
HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, os.path.join(HERE, '..', 'report'))
from mirror import sweep, guarded_shift, shift_amount, S, Q, E
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import matplotlib.ticker

ACC, GREY, LIGHT, INK = '#1F4E79', '#8C959F', '#C9D1DA', '#22272E'
plt.rcParams.update({'font.family': 'DejaVu Sans', 'font.size': 9, 'axes.spines.top': False,
                     'axes.spines.right': False, 'axes.edgecolor': GREY, 'xtick.color': INK,
                     'ytick.color': INK, 'axes.labelcolor': INK})
OUT = os.path.join(HERE, 'build')

def running():
    f0 = {0: 40, 1: 12, 2: 20}; f1 = sweep(10, [(0, 1), (2, 1)], f0)
    fig, axes = plt.subplots(1, 2, figsize=(6.4, 2.5), sharey=True)
    for ax, f, title in [(axes[0], f0, 'Before'), (axes[1], f1, 'After one sweep')]:
        vals = [f[i] for i in range(3)]; L = [0, 1, 2]
        ax.bar(range(3), vals, color=[ACC if i in (0, 1) else LIGHT for i in range(3)], width=0.6)
        for i, v in enumerate(vals): ax.text(i, v + 1, str(v), ha='center', color=INK)
        ax.axhline(10, color=GREY, ls='--', lw=1); ax.text(2, 5, 'floor 10', ha='center', color=INK, fontsize=8)
        ax.set_xticks(range(3), ['agent 0', 'agent 1', 'agent 2'])
        ax.set_title(f'{title}: S = {S(L, f)}, Q = {Q(L, f):,}, E = {E(L, f)}', fontsize=9, color=INK)
        ax.set_ylim(0, 48)
    axes[0].annotate('', xy=(0.78, 24), xytext=(0.3, 33), arrowprops=dict(arrowstyle='->', color=INK, lw=1.2))
    axes[0].text(0.62, 31, 't = 14', color=INK, fontsize=8)
    fig.tight_layout(); fig.savefig(os.path.join(OUT, 'fig_running.pdf'))

def ledger():
    rng = random.Random(7); n = 16
    pairs = [(i, (i + 1) % n) for i in range(n)] + [((i + 1) % n, i) for i in range(n)]
    rng.shuffle(pairs)
    f = {i: 10 + rng.randrange(0, 401) for i in range(n)}; L = list(range(n)); E0 = E(L, f)
    ks, Es, Ds, T2 = [0], [E0], [0], [0]; D = T = 0
    while True:
        moved = False
        for (u, v) in pairs:
            t = shift_amount(10, f, u, v)
            if t:
                x, y = f[u], f[v]; D += 2 * t * (x - y - t); T += t * t; moved = True
            f = guarded_shift(10, f, u, v)
        if not moved: break
        ks.append(ks[-1] + 1); Es.append(E(L, f)); Ds.append(D); T2.append(2 * T)
        assert Es[-1] + Ds[-1] == E0
    fig, ax = plt.subplots(figsize=(6.4, 2.6))
    K = 10
    ax.axhline(E0, color=GREY, lw=0.8, ls=':')
    ax.text(K, E0 * 1.03, f'E\u2080 = {E0:,}  (= E + D at every sweep)', ha='right', va='bottom', fontsize=8, color=INK)
    ax.plot(ks[:K + 1], Es[:K + 1], color=GREY, lw=2, marker='o', ms=3, label='remaining excess E')
    ax.plot(ks[:K + 1], Ds[:K + 1], color=ACC, lw=2, marker='o', ms=3, label='dissipated so far D')
    ax.plot(ks[:K + 1], T2[:K + 1], color=INK, lw=1, ls='--', label='2\u03a3t\u00b2 (F3: never above D)')
    ax.set_xlabel(f'sweeps (the run settles after {ks[-1]}; later sweeps change little)')
    ax.set_ylabel('energy units'); ax.set_xlim(0, K); ax.set_ylim(0, E0 * 1.15)
    ax.yaxis.set_major_formatter(matplotlib.ticker.FuncFormatter(lambda v, _: f'{int(v):,}'))
    ax.legend(loc='center right', frameon=False, fontsize=8)
    fig.tight_layout(); fig.savefig(os.path.join(OUT, 'fig_ledger.pdf'))
    return dict(n=n, E0=E0, sweeps=ks[-1], D=Ds[-1], E_end=Es[-1], twoT2=T2[-1])

def staircase():
    vals = [10, 11, 12, 13, 14, 15]
    fig, ax = plt.subplots(figsize=(6.4, 2.0))
    ax.bar(range(6), vals, color=ACC, width=0.55)
    for i, v in enumerate(vals): ax.text(i, v + 0.2, str(v), ha='center', color=INK)
    for i in range(5): ax.annotate('', xy=(i + 0.72, 8.6), xytext=(i + 0.28, 8.6), arrowprops=dict(arrowstyle='<->', color=GREY, lw=0.8))
    ax.set_ylim(8, 16.5); ax.set_xticks(range(6), [f'agent {i}' for i in range(6)])
    ax.set_title('A path of 6 agents (diameter 5), balanced: neighbours differ by 1, spread = 15 − 10 = 5', fontsize=9, color=INK)
    fig.tight_layout(); fig.savefig(os.path.join(OUT, 'fig_staircase.pdf'))

if __name__ == '__main__':
    running(); info = ledger(); staircase()
    print(info)
