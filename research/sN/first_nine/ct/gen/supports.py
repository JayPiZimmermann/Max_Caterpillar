"""Support families: independent enumeration, canonical table, DFS model (design prototype).
Exact integer arithmetic only.  Output is never evidence; Lean re-checks everything."""
from itertools import combinations, combinations_with_replacement, permutations
import json, sys, time

MASKS = [m for m in range(32) if bin(m).count('1') >= 2]          # 26 masks
MASKS27 = [0] + MASKS
REQS = [(T, T) for T in range(32) if bin(T).count('1') == 3] + \
       [(I, 1 << a) for I in range(32) if bin(I).count('1') == 4 for a in range(5) if I >> a & 1]
PERMS = list(permutations(range(5)))

def sat(q, m): return (m & q[0]) == m and (m & q[1]) != 0
def cover(l): return all(any(sat(q, m) for m in l) for q in REQS)
def perm_mask(s, m): return sum(1 << s[i] for i in range(5) if m >> i & 1)
PM = {s: [perm_mask(s, m) for m in range(32)] for s in PERMS}
def canon(l):
    best = None
    for s in PERMS:
        t = tuple(sorted(PM[s][m] for m in l))
        if best is None or t < best: best, bs = t, s
    return best, bs

def families():
    orbits = {}
    for l in combinations_with_replacement(MASKS27, 6):
        if cover(l):
            c, _ = canon(l)
            orbits.setdefault(c, []).append(l)
    return orbits

def dfs_stats():
    """Model of the Lean search: branch on the first unsatisfied requirement."""
    stats = {'nodes': 0, 'leaf6': 0, 'leaf5': 0, 'leaf_small': 0, 'dead': 0}
    leaves = []
    def go(chosen):
        stats['nodes'] += 1
        q = next((q for q in REQS if not any(sat(q, m) for m in chosen)), None)
        if q is None:
            if len(chosen) == 6: stats['leaf6'] += 1; leaves.append(tuple(chosen))
            elif len(chosen) == 5:
                stats['leaf5'] += 1
                for m in MASKS27: leaves.append(tuple([m] + chosen))
            else: stats['leaf_small'] += 1
            return
        if len(chosen) >= 6: stats['dead'] += 1; return
        for m in MASKS:
            if sat(q, m): go([m] + chosen)
    go([])
    return stats, leaves

if __name__ == '__main__':
    t = time.time()
    orb = families()
    fams = sorted(orb)
    print('families', len(fams), 'labelled', sum(len(v) for v in orb.values()), 'sec', time.time() - t)
    print('with zero', sum(1 for f in fams if f[0] == 0), 'two zeros', sum(1 for f in fams if f[1] == 0))
    st, leaves = dfs_stats()
    print(st, 'leaf lists', len(leaves), 'distinct sorted', len(set(tuple(sorted(l)) for l in leaves)))
    json.dump([list(f) for f in fams], open('families.json', 'w'))
