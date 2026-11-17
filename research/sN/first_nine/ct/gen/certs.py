"""Certificate generator for the six-row classification (exact integer/rational arithmetic).

For every canonical support family (ct/Core.lean `families`) and every sign profile, in the
order of the Lean function `profilesOf`, find a step list accepted by the Lean function
`checkProfile` (modelled exactly by `run`/`check_profile` below).

The output of this script is never evidence: the Lean kernel re-checks every step list.

Usage:
  python3 certs.py stats                 # search everything, print statistics, write certs.json
  python3 certs.py family F              # search one family, print statistics
"""
from fractions import Fraction
from itertools import permutations, product
from math import gcd
def lcm(a, b): return a * b // gcd(a, b)
import json, sys, time

FAMILIES = [[0, 3, 5, 10, 20, 24], [0, 3, 5, 10, 20, 25], [0, 3, 5, 14, 22, 24],
   [3, 3, 5, 10, 20, 24], [3, 3, 5, 10, 20, 25], [3, 3, 5, 12, 22, 24],
   [3, 3, 5, 14, 22, 24], [3, 3, 12, 20, 25, 26], [3, 5, 6, 9, 17, 24],
   [3, 5, 6, 9, 18, 24], [3, 5, 6, 9, 18, 28], [3, 5, 6, 9, 19, 24],
   [3, 5, 6, 9, 22, 24], [3, 5, 6, 9, 23, 24], [3, 5, 6, 11, 19, 24],
   [3, 5, 6, 11, 21, 24], [3, 5, 6, 11, 23, 24], [3, 5, 6, 15, 23, 24],
   [3, 5, 7, 10, 20, 24], [3, 5, 7, 10, 20, 25], [3, 5, 7, 10, 22, 24],
   [3, 5, 7, 14, 22, 24], [3, 5, 9, 14, 18, 20], [3, 5, 9, 14, 18, 28],
   [3, 5, 10, 12, 22, 25], [3, 5, 10, 13, 20, 24], [3, 5, 10, 13, 20, 25],
   [3, 5, 10, 13, 22, 24], [3, 5, 10, 15, 20, 24], [3, 5, 10, 15, 20, 25],
   [3, 5, 10, 20, 24, 31], [3, 5, 10, 20, 25, 25], [3, 5, 10, 20, 25, 26],
   [3, 5, 10, 20, 25, 27], [3, 5, 10, 20, 25, 30], [3, 5, 10, 20, 25, 31],
   [3, 5, 10, 22, 25, 28], [3, 5, 11, 14, 22, 24], [3, 5, 14, 14, 22, 24],
   [3, 5, 14, 15, 22, 24], [3, 5, 14, 22, 24, 25], [3, 5, 14, 22, 24, 26],
   [3, 5, 14, 22, 24, 27], [3, 5, 14, 22, 24, 30], [3, 5, 14, 22, 24, 31],
   [3, 12, 21, 22, 25, 26]]

BOWTIE = [[(1, 2), (1, 4), o1, (1, 8), (1, 16), o2]
          for o1 in [(2, 4), (4, 2)] for o2 in [(8, 16), (16, 8)]]
E0 = [(1, 1), (2, 0), (4, 0), (8, 0), (16, 0)]
ORDS = [list(p) for p in permutations(range(5))]

# ---------------------------------------------------------------- model of ct/Core.lean

def tb(m, i): return (m >> i) & 1 == 1
def ord_ok(o): return len(o) == 5 and sum(1 << i for i in set(o)) == 31 and all(i < 5 for i in o)
def leader(S, o): return next((i for i in o if tb(S, i)), 5)
def row_active(o, P, r):
    i = leader(r[0] | r[1], o)
    return tb(r[1], i) if tb(P, i) else tb(r[0], i)
def active_list(o, P, M): return tuple(row_active(o, P, r) for r in M)
def winner(P, o): return next((i for i in o[:-1] if tb(P, i)), o[-1])
def no_cross(C, r):
    S = r[0] | r[1]; x = S & C
    return x == 0 or x == S
def one_signed(C, r):
    return (r[0] & C == 0 and r[1] & C != 0) or (r[1] & C == 0 and r[0] & C != 0)
def all_rows(p, A, M): return all((not b) or p(r) for b, r in zip(A, M))
def lset(A, j): return tuple(False if k == j else b for k, b in enumerate(A))

def run(M, steps):
    cells, pairs, eqs, contra = [], [], [], False
    def geteq(e): return eqs[e] if e < len(eqs) else (0, 0)
    for st in steps:
        k = st[0]
        if k == 'flag':
            _, o, P = st
            if ord_ok(o): cells.append((active_list(o, P, M), winner(P, o)))
        elif k == 'cellEq':
            _, c, C = st
            if c < len(cells):
                A, a = cells[c]
                if all_rows(lambda r: no_cross(C, r), A, M): eqs.append((C, int(tb(C, a))))
        elif k == 'cellPeel':
            _, c, j, e = st
            if c < len(cells) and j < len(M) and e < len(eqs):
                A, a = cells[c]; C, rhs = eqs[e]
                if rhs == int(tb(C, a)) and one_signed(C, M[j]) and \
                        all_rows(lambda r: no_cross(C, r), lset(A, j), M):
                    cells.append((lset(A, j), a))
        elif k == 'pair':
            _, c, d = st
            if c < len(cells) and d < len(cells):
                pairs.append((tuple(x or y for x, y in zip(cells[c][0], cells[d][0])),
                              cells[c][1], cells[d][1]))
        elif k == 'pairPeel':
            _, p, j, C = st
            if p < len(pairs) and j < len(M):
                A, a, b = pairs[p]
                if tb(C, a) == tb(C, b) and one_signed(C, M[j]) and \
                        all_rows(lambda r: no_cross(C, r), lset(A, j), M):
                    pairs.append((lset(A, j), a, b))
        elif k == 'pairCut':
            _, p, C = st
            if p < len(pairs):
                A, a, b = pairs[p]
                if tb(C, a) != tb(C, b) and all_rows(lambda r: no_cross(C, r), A, M): contra = True
        elif k == 'derive':
            _, C, m, rhs, L, R = st
            ok = m != 0 and all(m * int(tb(C, i)) + sum(int(tb(geteq(e)[0], i)) for e in R)
                                == sum(int(tb(geteq(e)[0], i)) for e in L) for i in range(5)) \
                and m * rhs + sum(geteq(e)[1] for e in R) == sum(geteq(e)[1] for e in L)
            if ok:
                eqs.append((C, rhs)); contra = contra or (C == 0 and rhs != 0)
        else:
            raise ValueError(k)
    return cells, pairs, eqs, contra

def check_profile(M, steps):
    cells, pairs, eqs, contra = run(M, steps)
    return contra or (list(M) in BOWTIE and all(q in eqs for q in E0))

def row_choices(S):
    if S == 0: return [(0, 0)]
    return [(n, S - n) for n in range(32) if n != 0 and n != S and n & S == n]

def profiles_of(F): return [list(p) for p in product(*[row_choices(S) for S in F])]

# ---------------------------------------------------------------- search

def components(A, M):
    comps = [1 << i for i in range(5)]
    for b, r in zip(A, M):
        if not b: continue
        S = r[0] | r[1]
        hit = [c for c in comps if c & S]
        if len(hit) > 1:
            comps = [c for c in comps if not c & S] + [sum(hit)]
    return comps

class Basis:
    """Echelon basis of equations (indicator vector | rhs) with combinations over keys."""
    def __init__(self): self.rows = []   # (pivot, vec, rhs, combo)
    def reduce(self, vec, rhs):
        vec = list(vec); combo = {}
        for piv, bv, brhs, bc in self.rows:
            if vec[piv] != 0:
                f = vec[piv]
                vec = [x - f * y for x, y in zip(vec, bv)]; rhs -= f * brhs
                for k, c in bc.items(): combo[k] = combo.get(k, 0) + f * c
        return vec, rhs, combo        # original = sum combo_k eq_k + (vec, rhs)
    def add(self, key, C, rhs):
        """Returns a contradiction combo {key: coeff} (sum = (0, nonzero)) or None."""
        vec, r, combo = self.reduce([Fraction(int(tb(C, i))) for i in range(5)], Fraction(rhs))
        mine = {key: Fraction(1)}
        for k, c in combo.items(): mine[k] = mine.get(k, 0) - c
        mine = {k: c for k, c in mine.items() if c != 0}
        piv = next((i for i in range(5) if vec[i] != 0), None)
        if piv is None:
            return mine if r != 0 else None
        f = vec[piv]
        self.rows.append((piv, [x / f for x in vec], r / f, {k: c / f for k, c in mine.items()}))
        return None
    def express(self, C):
        """(combo, value) with 1_C = sum combo_k eq_k, or None."""
        vec, r, combo = self.reduce([Fraction(int(tb(C, i))) for i in range(5)], Fraction(0))
        if any(x != 0 for x in vec): return None
        return {k: c for k, c in combo.items() if c != 0}, -r

def int_combo(combo):
    m = 1
    for c in combo.values(): m = lcm(m, c.denominator)
    L, R = [], []
    for k, c in combo.items():
        n = int(c * m)
        (L if n > 0 else R).extend([k] * abs(n))
    return m, L, R

class Proof:
    """Builds a step list; keeps the indices of the facts."""
    def __init__(self, M):
        self.M = M; self.steps = []; self.ncell = 0; self.npair = 0; self.neq = 0
        self.flagidx = {}; self.eqidx = {}
    def flag(self, o, P):
        key = (tuple(o), P)
        if key not in self.flagidx:
            self.steps.append(('flag', list(o), P)); self.flagidx[key] = self.ncell; self.ncell += 1
        return self.flagidx[key]
    def cell_eq(self, c, C):
        key = (c, C)
        if key not in self.eqidx:
            self.steps.append(('cellEq', c, C)); self.eqidx[key] = self.neq; self.neq += 1
        return self.eqidx[key]
    def cell_peel(self, c, j, e):
        self.steps.append(('cellPeel', c, j, e)); self.ncell += 1; return self.ncell - 1
    def pair(self, c, d):
        self.steps.append(('pair', c, d)); self.npair += 1; return self.npair - 1
    def pair_peel(self, p, j, C):
        self.steps.append(('pairPeel', p, j, C)); self.npair += 1; return self.npair - 1
    def pair_cut(self, p, C): self.steps.append(('pairCut', p, C))
    def derive(self, C, m, rhs, L, R):
        self.steps.append(('derive', C, m, rhs, list(L), list(R))); self.neq += 1; return self.neq - 1

def flag_cells(M, Ps):
    """dict (A, a) -> (ord, P), first flag found."""
    S = [r[0] | r[1] for r in M]
    cells = {}
    for o in ORDS:
        lead = [leader(s, o) for s in S]
        for P in Ps:
            A = tuple((tb(r[1], i) if tb(P, i) else tb(r[0], i)) for r, i in zip(M, lead))
            key = (A, winner(P, o))
            if key not in cells: cells[key] = (o, P)
    return cells

def try_equations(M, cells):
    """Type (i): inconsistent component equations.  Returns steps or None."""
    eqs = {}                      # (C, rhs) -> cell key
    for (A, a) in cells:
        for C in components(A, M):
            eqs.setdefault((C, int(tb(C, a))), (A, a))
    def emit(combo):
        m, L, R = int_combo(combo)
        pf = Proof(M); idx = {}
        for key in sorted(set(L + R)):
            c = pf.flag(*cells[eqs[key]]); idx[key] = pf.cell_eq(c, key[0])
        rl = sum(k[1] for k in L); rr = sum(k[1] for k in R)
        if rl < rr: L, R, rl, rr = R, L, rr, rl
        pf.derive(0, 1, rl - rr, [idx[k] for k in L], [idx[k] for k in R])
        return pf.steps
    keys = sorted(eqs)
    byC = {}
    for (C, rhs) in keys: byC.setdefault(C, set()).add(rhs)
    for C, s in byC.items():                              # two equations
        if len(s) == 2: return emit({(C, 0): Fraction(-1), (C, 1): Fraction(1)})
    for (C3, r3) in keys:                                 # three equations
        for (C1, r1) in keys:
            if C1 & C3 == C1 and C1 != C3 and C1 < C3 - C1:
                C2 = C3 - C1
                for r2 in byC.get(C2, ()):
                    if r1 + r2 != r3:
                        return emit({(C3, r3): Fraction(1), (C1, r1): Fraction(-1), (C2, r2): Fraction(-1)})
    B = Basis()
    for key in keys:
        combo = B.add(key, key[0], key[1])
        if combo is not None: return emit(combo)
    return None

def cut_table(M):
    cuts = {}
    for C in range(1, 31):
        crossing = tuple(not no_cross(C, r) for r in M)
        signed = tuple(one_signed(C, r) for r in M)
        cuts[C] = (crossing, signed)
    return cuts

def try_pair(M, cells):
    """Type (ii): two flags with the same active set and different winners."""
    cuts = cut_table(M)
    byA = {}
    for (A, a) in cells: byA.setdefault(A, []).append(a)
    for A0, ws in sorted(byA.items()):
        ws = sorted(ws)
        for x in range(len(ws)):
            for y in range(x + 1, len(ws)):
                a, b = ws[x], ws[y]
                A = A0; peel = []
                while True:
                    old = A
                    for C, (crossing, signed) in cuts.items():
                        if tb(C, a) != tb(C, b): continue
                        one = [j for j in range(len(M)) if A[j] and crossing[j]]
                        if len(one) == 1 and signed[one[0]]:
                            peel.append((one[0], C)); A = lset(A, one[0])
                    if A == old: break
                for C, (crossing, _) in cuts.items():
                    if tb(C, a) != tb(C, b) and not any(A[j] and crossing[j] for j in range(len(M))):
                        pf = Proof(M)
                        c = pf.flag(*cells[(A0, a)]); d = pf.flag(*cells[(A0, b)])
                        p = pf.pair(c, d)
                        for j, C2 in peel: p = pf.pair_peel(p, j, C2)
                        pf.pair_cut(p, C)
                        return pf.steps
    return None

def try_global(M, cells, want_e0=False):
    """Saturation in the full proof system with dependency tracking.
    Facts: ('cell', A, a) and ('eq', C, rhs)."""
    cuts = cut_table(M)
    why = {}                       # fact -> derivation
    B = Basis()
    contra = [None]
    cellset = []
    def add_eq(key, how):
        if key in why: return
        why[key] = how
        combo = B.add(key, key[1], key[2])
        if combo is not None and contra[0] is None: contra[0] = combo
    def add_cell(key, how):
        if key in why: return
        why[key] = how; cellset.append(key)
        _, A, a = key
        for C in components(A, M): add_eq(('eq', C, int(tb(C, a))), ('cellEq', key))
    for (A, a), fl in sorted(cells.items()): add_cell(('cell', A, a), ('flag', fl))
    progress = True
    while contra[0] is None and progress and not want_e0:
        progress = False
        for key in list(cellset):
            _, A, a = key
            for C, (crossing, signed) in cuts.items():
                one = [j for j in range(len(M)) if A[j] and crossing[j]]
                if len(one) != 1 or not signed[one[0]]: continue
                new = ('cell', lset(A, one[0]), a)
                if new in why: continue
                ex = B.express(C)
                if ex is None or ex[1] != int(tb(C, a)): continue
                eqk = ('eq', C, int(tb(C, a)))
                if eqk not in why: why[eqk] = ('derive', ex[0])
                add_cell(new, ('cellPeel', key, one[0], eqk)); progress = True
                if contra[0] is not None: break
            if contra[0] is not None: break
    pf = Proof(M); done = {}
    def mat(key):
        if key in done: return done[key]
        how = why[key]
        if how[0] == 'flag': r = pf.flag(*how[1])
        elif how[0] == 'cellEq': r = pf.cell_eq(mat(how[1]), key[1])
        elif how[0] == 'cellPeel':
            c = mat(how[1]); e = mat(how[3]); r = pf.cell_peel(c, how[2], e)
        elif how[0] == 'derive':
            m, L, R = int_combo(how[1])
            r = pf.derive(key[1], m, key[2], [mat(k) for k in L], [mat(k) for k in R])
        done[key] = r; return r
    if want_e0:
        if contra[0] is not None: return None
        for (C, rhs) in E0:
            key = ('eq', C, rhs)
            if key in why: mat(key); continue
            ex = B.express(C)
            if ex is None or ex[1] != rhs: return None
            m, L, R = int_combo(ex[0])
            pf.derive(C, m, rhs, [mat(k) for k in L], [mat(k) for k in R])
        return pf.steps
    if contra[0] is None: return None
    m, L, R = int_combo(contra[0])
    rl = sum(k[2] for k in L); rr = sum(k[2] for k in R)
    if rl < rr: L, R, rl, rr = R, L, rr, rl
    pf.derive(0, 1, rl - rr, [mat(k) for k in L], [mat(k) for k in R])
    return pf.steps

def certify(M):
    """Returns (kind, steps)."""
    if list(M) in BOWTIE:
        st = try_global(M, flag_cells(M, [0]), want_e0=True) or \
             try_global(M, flag_cells(M, range(32)), want_e0=True)
        kind = 'bowtie'
    else:
        cells = flag_cells(M, [0]); st = try_equations(M, cells); kind = 'eqneg'
        if st is None:
            cells = flag_cells(M, range(32)); st = try_equations(M, cells); kind = 'eqsigned'
        if st is None: st = try_pair(M, cells); kind = 'pair'
        if st is None: st = try_global(M, cells); kind = 'global'
    if st is None: return 'FAIL', None
    assert check_profile(M, st), (M, st)
    return kind, st

# ---------------------------------------------------------------- Lean emission

def lean_step(st):
    k = st[0]
    if k == 'flag': return f'.flag {st[1]} {st[2]}'
    if k == 'derive': return f'.derive {st[1]} {st[2]} {st[3]} {st[4]} {st[5]}'
    return '.' + k + ' ' + ' '.join(str(x) for x in st[1:])

def lean_steps(steps): return '[' + ', '.join(lean_step(s) for s in steps) + ']'

OPS = {'flag': 1, 'cellEq': 2, 'cellPeel': 3, 'pair': 4, 'pairPeel': 5, 'pairCut': 6, 'derive': 7}

def digits(steps):
    """Base-256 digit stream (see ct/Core.lean `decode`)."""
    ds = []
    for st in steps:
        ds.append(OPS[st[0]])
        if st[0] == 'flag': ds += list(st[1]) + [st[2]]
        elif st[0] == 'derive': ds += [st[1], st[2], st[3], len(st[4])] + list(st[4]) + [len(st[5])] + list(st[5])
        else: ds += list(st[1:])
    assert all(0 <= d < 256 for d in ds) and len(steps) <= 1000
    return ds

def decode(n):
    """Model of the Lean decoder."""
    out = []
    def take(k):
        nonlocal n
        l = []
        for _ in range(k): l.append(n % 256); n //= 256
        return l
    while True:
        op = take(1)[0]
        if op == 1: o = take(5); out.append(('flag', o, take(1)[0]))
        elif op == 2: out.append(('cellEq', *take(2)))
        elif op == 3: out.append(('cellPeel', *take(3)))
        elif op == 4: out.append(('pair', *take(2)))
        elif op == 5: out.append(('pairPeel', *take(3)))
        elif op == 6: out.append(('pairCut', *take(2)))
        elif op == 7:
            C, m, rhs = take(3); L = take(take(1)[0]); R = take(take(1)[0])
            out.append(('derive', C, m, rhs, L, R))
        else: return out

def emit_lean(f, chunk, path, tag):
    """Write one Lean file checking family `f` in chunks of `chunk` profiles."""
    lines = ['import research.sN.first_nine.ct.Core', '',
             '/-! Generated by ct/gen/certs.py; do not edit. -/', '',
             'set_option autoImplicit false', '', 'noncomputable section', '',
             'namespace MaxCaterpillar.Frontier.FirstNine.CT.Data', '']
    profs = profiles_of(FAMILIES[f])
    for ci, lo in enumerate(range(0, len(profs), chunk)):
        body = []
        for M in profs[lo:lo + chunk]:
            kind, st = certify(M)
            assert st is not None, (f, M)
            n = sum(x << (8 * k) for k, x in enumerate(digits(st)))
            assert check_profile(M, decode(n)), (f, M)
            body.append(str(n))
        lines.append(f'def cert{tag}_{f}_{ci} : List Nat := [')
        lines.append(',\n'.join(body) + ']')
        lines.append('')
        lines.append(f'theorem chk{tag}_{f}_{ci} : checkAllEnc (chunkOf {f} {lo} {chunk}) cert{tag}_{f}_{ci} = true := by')
        lines.append('  kernel_rfl')
        lines.append('')
    lines.append(f'theorem len{tag}_{f} : llen (profilesOf (lgetD families {f} [])) = {len(profs)} := by')
    lines.append('  kernel_rfl')
    lines.append('')
    lines.append('end MaxCaterpillar.Frontier.FirstNine.CT.Data')
    open(path, 'w').write('\n'.join(lines) + '\n')

def main():
    t = time.time()
    if sys.argv[1] == 'lean':
        emit_lean(int(sys.argv[2]), int(sys.argv[3]), sys.argv[4], sys.argv[5] if len(sys.argv) > 5 else '')
        return
    which = range(len(FAMILIES)) if sys.argv[1] == 'stats' else [int(sys.argv[2])]
    out = {}; kinds = {}; nflags = 0; nsteps = 0; total = 0
    for f in which:
        res = []
        for M in profiles_of(FAMILIES[f]):
            kind, st = certify(M)
            kinds[kind] = kinds.get(kind, 0) + 1; total += 1
            if st is not None:
                nflags += sum(1 for s in st if s[0] == 'flag'); nsteps += len(st)
            res.append([kind, st])
        out[f] = res
        print('family', f, FAMILIES[f], 'profiles', len(res), 'cumulative', kinds,
              'sec', round(time.time() - t, 1), flush=True)
    print('total', total, kinds, 'flags', nflags, 'steps', nsteps)
    if sys.argv[1] == 'stats': json.dump(out, open('certs.json', 'w'))

if __name__ == '__main__':
    main()
