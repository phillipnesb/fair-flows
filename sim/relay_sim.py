#!/usr/bin/env python3
"""Covenant Relay beside flooding on a sparse mobile network. Pure Python, fixed seed.
Model (assumptions, not measurements): devices walk (random waypoint, 1.0-1.5 m/s) in a
10 km x 10 km area; two devices are in contact when within 1.5 km; time step 60 s; no collisions.
A flood with hop limit H reaches every device within H+1 hops in the current contact graph; a
device rebroadcasts only if a neighbour has not yet heard the packet, which favours flooding.
Every message is sent in six ways, over the same walks:
  flood3, flood7   up to 5 floods, one minute apart, with H = 3 or 7; then the sender gives up
  every5, every15, every30
                   a flood with H = 3 every 5, 15 or 30 minutes for 6 hours, until one arrives
  relay            one flood with H = 3; if it fails, 8 copies are carried for up to 6 hours and
                   handed over by the guarded move (floor 1); a holder in contact with the
                   destination delivers
Compare the relay with the senders who keep trying: they have the same 6 hours. flood3 and flood7
stop within 5 minutes, which is most of the reason why they deliver so much less.
A flooding sender learns at no cost that the message arrived, and stops; the relay's copies go on
changing hands to the end. tx_per_msg counts floods, hand-overs and the final delivery, not
beacons, signed grants or acknowledgements. Latencies are of delivered messages only.
Each carried message is checked against the proved rules: every minute, that there are 8 copies
and each holder keeps one; at the end, that the hand-overs are within the bound. A violation
makes the script fail. Writes sim/relay_results.json."""
import json, math, os, random
SEED = 20261130; AREA = 10000.0; RANGE = 1500.0; STEP = 60; TTL = 360; COPIES = 8
SENDERS = {'flood3': (3, range(5)), 'flood7': (7, range(5)),       # name -> hop limit, minutes of the floods
           **{f'every{m}': (3, range(0, TTL + 1, m)) for m in (5, 15, 30)}}
OUT = os.path.join(os.path.dirname(os.path.abspath(__file__)), 'relay_results.json')

def hg(x, y): return (x - y) // 2 if y + 2 <= x else 0

def trace(n, steps, rng):
    pos = [(rng.uniform(0, AREA), rng.uniform(0, AREA)) for _ in range(n)]
    goal = [(rng.uniform(0, AREA), rng.uniform(0, AREA)) for _ in range(n)]
    spd = [rng.uniform(1.0, 1.5) * STEP for _ in range(n)]
    out = []
    for _ in range(steps):
        adj = [[] for _ in range(n)]
        for i in range(n):
            xi, yi = pos[i]
            for j in range(i + 1, n):
                dx = xi - pos[j][0]; dy = yi - pos[j][1]
                if dx * dx + dy * dy <= RANGE * RANGE: adj[i].append(j); adj[j].append(i)
        out.append(adj)
        for i in range(n):
            (x, y), (gx, gy) = pos[i], goal[i]; d = math.hypot(gx - x, gy - y)
            if d <= spd[i]:
                pos[i] = (gx, gy); goal[i] = (rng.uniform(0, AREA), rng.uniform(0, AREA))
            else: pos[i] = (x + (gx - x) * spd[i] / d, y + (gy - y) * spd[i] / d)
    return out

def flood(adj, src, dst, H):
    """returns (delivered, transmissions) for one managed flood."""
    heard = {src}; tx = 1
    for v in adj[src]: heard.add(v)
    level = list(adj[src])
    for _ in range(H):
        nxt = []
        for u in level:
            new = [v for v in adj[u] if v not in heard]
            if new:
                tx += 1
                for v in new: heard.add(v); nxt.append(v)
        level = nxt
    return dst in heard, tx

def run(n, trials, msgs, rng):
    res = {k: dict(delivered=0, tx=0, lat=[]) for k in (*SENDERS, 'relay')}
    total = carried = viol = max_hand = 0
    bound = (COPIES * COPIES - COPIES * COPIES // n) // 2
    for _ in range(trials):
        tr = trace(n, TTL + 400, rng)
        for _ in range(msgs):
            t0 = rng.randrange(0, 395); src, dst = rng.sample(range(n), 2); total += 1
            for name, (H, minutes) in SENDERS.items():
                tx = 0
                for a in minutes:
                    ok, c = flood(tr[t0 + a], src, dst, H); tx += c
                    if ok: res[name]['delivered'] += 1; res[name]['lat'].append(a); break
                res[name]['tx'] += tx
            ok, tx = flood(tr[t0], src, dst, 3)
            if ok:
                res['relay']['delivered'] += 1; res['relay']['lat'].append(0); res['relay']['tx'] += tx
                continue
            carried += 1; f = {src: COPIES}; hand = 0; done = None
            for t in range(t0 + 1, t0 + TTL + 1):
                adj = tr[t]
                if done is None and any(dst in adj[h] for h in f):
                    done = t - t0; tx += 1
                pairs = [(u, v) for u in list(f) for v in adj[u] if v != dst]
                rng.shuffle(pairs)
                for u, v in pairs:
                    x, y = f.get(u, 0), f.get(v, 0)
                    m = min(max(x - 1, 0), hg(x, y))
                    if m:
                        f[u] = x - m; f[v] = y + m; hand += 1; tx += 1
                viol += sum(f.values()) != COPIES or min(f.values()) < 1
            viol += hand > bound; max_hand = max(max_hand, hand)
            res['relay']['tx'] += tx
            if done is not None: res['relay']['delivered'] += 1; res['relay']['lat'].append(done)
    out = dict(n=n, messages=total, carried=carried, violations=viol, max_handoffs=max_hand,
               handoff_bound=bound)
    for k, r in res.items():
        lat = sorted(r['lat'])
        out[k] = dict(delivery=r['delivered'] / total, tx_per_msg=r['tx'] / total,
                      median_latency_min=(lat[len(lat) // 2] if lat else None),
                      p90_latency_min=(lat[int(len(lat) * 0.9)] if lat else None))
    return out

def time_on_air_ms(payload, sf=11, bw=250000, cr=1, preamble=16):
    """Semtech LoRa time-on-air formula (explicit header, CRC on, low-data-rate optimisation
    when the symbol time exceeds 16 ms)."""
    ts = (2 ** sf) / bw * 1000.0; de = 1 if ts > 16 else 0
    n = 8 + max(math.ceil((8 * payload - 4 * sf + 28 + 16) / (4 * (sf - 2 * de))) * (cr + 4), 0)
    return (preamble + 4.25) * ts + n * ts

if __name__ == '__main__':
    rng = random.Random(SEED)
    rows = [run(n, 4, 150, rng) for n in (10, 20, 40, 80)]
    air = {str(p): round(time_on_air_ms(p), 1) for p in (16, 19, 40, 83, 119, 219)}
    json.dump(dict(seed=SEED, params=dict(area_m=AREA, range_m=RANGE, step_s=STEP, ttl_steps=TTL,
              copies=COPIES), rows=rows, time_on_air_ms=air), open(OUT, 'w'), indent=1)
    for r in rows:
        print(r['n'], 'carried', r['carried'], 'viol', r['violations'], 'hand', r['max_handoffs'], '/', r['handoff_bound'],
              {k: (round(r[k]['delivery'], 3), round(r[k]['tx_per_msg'], 1), r[k]['median_latency_min'], r[k]['p90_latency_min']) for k in (*SENDERS, 'relay')})
    print(air)
    if any(r['violations'] for r in rows):
        raise SystemExit('a proved rule was violated in simulation')
