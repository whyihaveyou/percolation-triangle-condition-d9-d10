#!/usr/bin/env python3
"""Independent finite checks. Run with Python 3.9+ and redirect stdout to JSON.
No project code or data are loaded. Paths give E' and the genuine disjoint events.
All probabilities in this file use exact rational arithmetic.
"""
import hashlib
import json
from collections import Counter, defaultdict
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path

if not __debug__:
    raise RuntimeError('Assertions must be enabled')
cache = lru_cache(None)


def submasks(g):
    s = g
    while True:
        yield s
        if not s:
            return
        s = (s - 1) & g


def bits(seq):
    return sum(1 << i for i in set(seq))


def oriented(path):
    return tuple(zip(path, path[1:]))


def split(path, b):
    i = path.index(b)
    return path[:i+1], path[i:]


class Graph:
    def __init__(self, name, n, edges):
        self.name = name
        self.V = V = range(n)
        self.n = n
        self.edges = list(edges)
        self.full = (1 << len(self.edges)) - 1
        self.vertices = (1 << n) - 1
        self.edge = {(x, y): 1 << i for i, (u, v) in enumerate(self.edges)
                     for x, y in [(u, v), (v, u)]}
        self.adj = [[v for v in V if (x, v) in self.edge] for x in V]
        self.star = [sum(self.edge[x, v] for v in self.adj[x]) for x in V]
        self.hit = [sum(1 << a for a in range(1 << n) if a & t) for t in range(1 << n)]
        self.all_paths = defaultdict(list)
        self.mask = {}
        def extend(path, g):
            self.mask[path] = g
            self.all_paths[path[0], path[-1]].append(path)
            for v in self.adj[path[-1]]:
                if v not in path:
                    extend(path + (v,), g | self.edge[path[-1], v])
        for h in V:
            extend((h,), 0)
        for paths in self.all_paths.values():
            paths.sort(key=lambda x: (len(x), x))

    @cache
    def paths(self, g, h, x):
        return tuple(w for w in self.all_paths[h, x] if not self.mask[w] & ~g)

    @cache
    def component(self, g, h):
        return bits(x for x in self.V if self.paths(g, h, x))

    @cache
    def events(self, g, h):
        # One bit per through-set. Intersect oriented path lists, without a bridge finder.
        thru = [0] * self.n
        common = [()] * self.n
        for x in self.V:
            paths = self.paths(g, h, x)
            if not paths:
                continue
            shared = oriented(paths[0])
            good = (1 << (1 << self.n)) - 1
            for w in paths:
                good &= self.hit[bits(w)]
                shared = tuple(e for e in shared if e in oriented(w))
            common[x] = shared
            thru[x] = good
        prime = thru.copy()
        for x in self.V:
            for c, j in common[x]:
                prime[x] &= ~thru[c]
        return thru, prime, common

    def certificates(self):
        h = 0
        checks = Counter()
        def verify(g, parts, pairs):
            assert len(parts) == len(pairs)
            used = 0
            for w, pair in zip(parts, pairs):
                assert (w[0], w[-1]) == pair
                assert self.mask[w] & ~g == 0 and not used & self.mask[w]
                used |= self.mask[w]
        def arm(g, y, base):
            net = set().union(*base)
            w = min((self.paths(g, y, v)[0] for v in net), key=lambda p: (len(p), p))
            assert not set(w[:-1]) & net
            return w[-1], w[::-1]
        def pair(g, u, c):
            return next((r, s) for r in self.paths(g, u, c) for s in self.paths(g, u, c)
                        if self.mask[r] & self.mask[s] == 0)
        for g in range(self.full + 1):
            thru, prime, common = self.events(g, h)
            connected = [y for y in self.V if self.paths(g, h, y)]
            for c in connected:
                for A in range(1 << self.n):
                    test = 1 << A
                    eligible = [(a, j) for a, j in common[c] if thru[a] & test]
                    first = [(a, j) for a, j in common[c] if prime[a] & test]
                    assert first == eligible[:1]
                    assert bool(thru[c] & test) == bool(first or prime[c] & test)
                    checks['first_cut'] += 1
                    if not prime[c] & test:
                        continue
                    if A >> c & 1:
                        u = z = c
                        pref = self.paths(g, h, c)[0]
                        r = s = (c,)
                    else:
                        if common[c]:
                            a, u = common[c][-1]
                            w = next(w for w in self.paths(g, h, a) if not bits(w) & A)
                            pref = w + (u,)
                        else:
                            u, pref = h, (h,)
                        assert u != c and not bits(pref[:-1]) & A
                        r, s = pair(g, u, c)
                        assert not set(pref[:-1]) & (set(r) | set(s))
                        assert bits(r) & A and bits(s) & A
                        z = next(v for v in r if A >> v & 1)
                    verify(g, (pref, *split(r, z), s), [(h,u),(u,z),(z,c),(u,c)])
                    checks['terminal'] += 1
                    if h != c:
                        blocked = [j for j in self.adj[c] if self.paths(g & ~self.edge[c,j], h, j)]
                        assert len(blocked) >= 1 + int(bool(A & 1))
                        checks['exits'] += 1
                    for y in connected:
                        b, extra = arm(g, y, (pref, r, s))
                        if c == z:
                            verify(g, (*split(pref,b), extra), [(h,b),(b,c),(b,y)])
                            checks['I'] += 1
                        elif b in pref[:-1]:
                            verify(g, (*split(pref,b), *split(r,z), s, extra),
                                   [(h,b),(b,u),(u,z),(z,c),(u,c),(b,y)])
                            checks['D'] += 1
                        else:
                            left, right = (r, s) if b in r else (s, r)
                            zz = next(v for v in right if A >> v & 1)
                            verify(g, (pref, *split(right,zz), *split(left,b), extra),
                                   [(h,u),(u,zz),(zz,c),(u,b),(b,c),(b,y)])
                            checks['E'] += 1
                            checks['reselected_z'] += int(zz != z)
                        if A == 1:
                            f, k = pair(g, h, c)
                            b, extra = arm(g, y, (f, k))
                            if b not in f:
                                f, k = k, f
                            verify(g, (*split(f,b), k, extra), [(h,b),(b,c),(h,c),(b,y)])
                            checks['source'] += 1
                        for e in self.adj[h]:
                            if A != 1 << e or g & self.edge[h,e]:
                                continue
                            pre = self.paths(g, h, e)[0]
                            f, k = pair(g, e, c)
                            assert set(pre) & (set(f) | set(k)) == {e}
                            b, extra = arm(g, y, (pre, f, k))
                            if b in pre[:-1]:
                                verify(g, (*split(pre,b), f, k, extra),
                                       [(h,b),(b,e),(e,c),(e,c),(b,y)])
                                checks['dir_prefix'] += 1
                            else:
                                if b not in f:
                                    f, k = k, f
                                verify(g, (pre, *split(f,b), k, extra),
                                       [(h,e),(e,b),(b,c),(e,c),(b,y)])
                                checks['dir_suffix'] += 1
        return dict(graph=self.name, subgraphs=self.full+1, counts=checks)


def rational(G, p, depth=3):
    V, star, adj = G.V, G.star, G.adj
    N, D = p.numerator, p.denominator
    den = D ** len(G.edges)
    stats = Counter()
    rows = list(product(V, repeat=2))
    @cache
    def law(B):
        free = G.full & ~B
        weights = []
        for g in submasks(free):
            w = N**bin(g).count('1') * (D-N)**bin(free^g).count('1') * D**bin(B).count('1')
            weights.append((g,w))
        assert sum(w for g,w in weights) == den
        return weights

    @cache
    def obs(B, h):
        data = []
        for g,w in law(B):
            thru, prime, _ = G.events(g,h)
            options = []
            for (c,j),edge in G.edge.items():
                if B & edge or not prime[c]:
                    continue
                K = G.component(g & ~edge,h)
                if not K >> j & 1:
                    assert G.events(g & ~edge,h)[1][c] == prime[c]
                    assert K >> c & 1
                    options.append((c,j,K))
            data.append((w,thru,prime,options))
        return data

    @cache
    def step(B,h,L,A):
        # P and Z numerators live on the original layer. T excludes its scalar p here.
        P, Z, T = [0]*G.n, [0]*G.n, Counter()
        for w,thru,prime,options in obs(B,h):
            for x in V:
                if thru[x] >> A & 1:
                    P[x] += w
                if prime[x] >> A & 1:
                    Z[x] += w
            for c,j,K in options:
                if prime[c] >> A & 1 and not L >> j & 1:
                    T[c,j,K|L] += w
        return P,Z,T

    def tau(B,h):
        return step(B,h,0,1 << h)[0]
    for h in V:
        initial = [(B,0) for B in submasks(star[h])]
        for L in submasks(G.vertices ^ (1 << h)):
            if L:
                B = 0
                for a in V:
                    if L >> a & 1:
                        B |= star[a]
                initial.append((B,L))
        for B,L in initial:
            for A in range(1 << G.n):
                P,Z,T = step(B,h,L,A)
                rhs = [0]*G.n
                loss = [0]*G.n
                for (c,j,S),w in T.items():
                    f = tau(star[c],j)
                    b = step(star[c], j, 1 << c, S)[0]
                    smaller = step(star[c],j,1 << c,S & ~L)[0]
                    for x in V:
                        rhs[x] += w*(f[x]-b[x])
                        loss[x] += w*(b[x]-smaller[x])
                for x in V:
                    assert (P[x]-Z[x])*D*den == rhs[x]*N
                    assert loss[x] >= 0
                    stats['R'] += 1
                    stats['drop_L_fails'] += int(loss[x] != 0)

    @cache
    def packing(pairs):
        # Enumerate edge sets of disjoint families, retaining repeated connection demands.
        if not pairs:
            return frozenset([0])
        masks = packing(pairs[1:])
        return frozenset(u | G.mask[w] for u in masks for w in G.all_paths[pairs[0]] if not u & G.mask[w])
    @cache
    def prob(pairs):
        pack = packing(pairs)
        return F(sum(w for g,w in law(0) if any(not q & ~g for q in pack)), den)
    def circ(*pairs):
        return prob(tuple(sorted(tuple(sorted(pair)) for pair in pairs if pair[0] != pair[1])))
    def tri(u,z,x):
        return circ((u,z),(u,x),(z,x))
    def box(u,z,b,c):
        return circ((u,z),(u,b),(z,c),(b,c))
    t = {(u,v):circ((u,v)) for u,v in rows}
    K, M, C = {}, {}, {}
    for a,w in rows:
        for h in adj[a]:
            key = a,w,h
            K[key], M[key], C[key] = Counter(), Counter(), Counter()
            for z in V:
                if z in (a,h):
                    continue
                f = p*t[w,z]
                for c in V:
                    K[key][c] += f*sum(t[h,u]*tri(u,z,c) for u in V)
                    for b in V:
                        if c == z:
                            q = t[h,b]*t[b,c]
                        else:
                            q = t[h,b]*sum(t[b,u]*tri(u,z,c) for u in V if b != u)
                            q += sum(t[h,u]*box(u,z,b,c) for u in V)
                        M[key][c,b] += f*q
            for c in V:
                if c != a:
                    C[key][c,a] = K[key][c]
    if G.name == 'C6':
        # Independent reduction modulo translations. Compare all rows, including carry.
        m = G.n
        T = lambda x: t[0,x%m]
        J = [sum(tri(0,k,s) for s in V) for k in V]
        B = Counter()
        for k,s in rows:
            bd = sum(T(j)*tri(j,k,s) for j in V if j and k != s)
            be = sum(box(0,k,l,(l+s)%m) for l in V if (l+s)%m != k)
            if k == 0 or s == 0:
                assert be == J[k+s]-tri(0,k+s,k+s)
            B[k,s] = int(k == s)+(bd+be)/T(k)
            # The reflected pair has opposite formal displacement before quotienting.
            for l in V:
                q = (k-s-l)%m
                assert box(0,k,l,(l+s)%m) == box(0,k,q,(q+s)%m)
        bridge = {}
        for v,k in rows:
            bridge[v,k] = p*T(k)*sum(T(v-l-k)*T(l-e) for e in adj[0] for l in V if (l+k)%m not in (0,e))
            assert T(v)*B[v,k] == T(k)*B[k,v]
        for v,k in rows:
            assert T(v)*bridge[v,k] == T(k)*bridge[k,v]
        for a,w in rows:
            v = (w-a)%m
            assert sum(sum(K[a,w,h].values()) for h in adj[a]) == sum(bridge[v,k]*J[k]/T(k) for k in V)
            for r in V:
                raw = sum(M[a,w,h][c,(c+r)%m] for h in adj[a] for c in V)
                assert raw == sum(bridge[v,k]*B[k,(-r)%m] for k in V)
                single = sum(C[a,w,h][c,(c+r)%m] for h in adj[a] for c in V)
                assert single == (sum(K[a,w,h][(a-r)%m] for h in adj[a]) if r else 0)
                stats['translated_row_entries'] += 1
    def cover(source, n, head=None, carry=True):
        assert n > 0
        for i in range(n):
            out = Counter()
            for (a,w),v in source.items():
                if v:
                    for h in ([head] if i == 0 and head is not None else adj[a]):
                        key = a,w,h
                        if i+1 == n:
                            choices = [K[key]]
                        else:
                            choices = [M[key],C[key]] if carry else [M[key]]
                        for row in choices:
                            for k,q in row.items():
                                out[k] += v*q
            source = out
        return out

    def expand(initial):
        # Return T^r Z, T^r P, T^r Y for each order. No alternating sums in the recursion.
        history = []
        for r in range(depth+2):
            z,rest,y = Counter(),Counter(),Counter()
            nxt = Counter()
            for state,mass in initial.items():
                P,Z,T = step(*state)
                for x in V:
                    z[x] += mass*F(Z[x],den)
                    rest[x] += mass*F(P[x],den)
                count = Counter()
                for (c,j,S),wt in T.items():
                    count[c] += wt
                    newmass = mass*p*F(wt,den)
                    nxt[star[c],j,1 << c,S] += newmass
                    for x,v in enumerate(tau(star[c],j)):
                        y[x] += newmass*F(v,den)
                for c in V:
                    if c != state[1] or not (state[3] >> c & 1):
                        assert count[c] <= (len(adj[c])-1)*Z[c]
            for x in V:
                y[x] += z[x]
            history.append((z,rest,y))
            initial = nxt
        return history

    root = {(a,b):tri(0,a,b) for a,b in rows}
    ord_hist = expand({(0,0,0,1):F(1)})
    for r in range(depth+1):
        upper = cover(root,r) if r else {x:tri(0,0,x) for x in V}
        for x in V:
            assert ord_hist[r][0][x] <= upper[x]
            assert t[0,x] == sum((-1)**i*ord_hist[i][2][x] for i in range(r+1)) + (-1)**(r+1)*ord_hist[r+1][1][x]
            stats['ordinary_coefficient_and_remainder'] += 1
    witness = {}
    for e in adj[0]:
        be = G.edge[0,e]
        outer = Counter()
        for g,wt in law(be):
            A = G.component(g,0)
            if not A >> e & 1:
                outer[star[0],e,1,A] += p*F(wt,den)
        mu = sum(outer.values())
        eps = 1-mu/p
        H = expand({(be,0,0,1 << e): F(1)})
        J = expand(outer)
        source = {(a,b): eps*tri(e,a,b) + tri(e,e,a)*(eps if b == 0 else (0 if b == e else t[0,b]*t[b,e])) for a,b in rows}
        for r in range(depth+1):
            first = cover(source,r) if r else {x:eps*tri(e,e,x) for x in V}
            if r:
                second = cover({(0,0):F(1)},r,head=e)
            for x in V:
                lhs = t[0,x]-F(tau(star[e],0)[x],den)
                lead = mu*F(tau(star[0],e)[x],den)
                assert lhs == lead+H[0][1][x]-J[0][1][x]
                assert H[r][0][x] <= first[x]
                if r:
                    assert J[r-1][0][x] <= second[x]
                    stats['direction_second'] += 1
                partial = lead+sum((-1)**i*H[i][2][x] for i in range(r+1))-sum((-1)**i*J[i][2][x] for i in range(r))
                ra = (-1)**(r+1)*H[r+1][1][x]
                rb = (-1)**r*J[r][1][x]
                assert lhs == partial+ra-rb
                stats['direction_first_and_remainder'] += 1
                key = 'missing_D_at_zero_fails' if r == 0 else 'wrong_plus_fails'
                stats[key] += int(bool(rb))
                if G.name == 'C4' and e == 1 and (r,x) in [(0,2),(1,0)]:
                    assert ra == 0
                    assert rb == (p**4*(1-p) if not r else -p**6*(1-p))
                    witness[f'm={r},x={x}'] = dict(lhs=str(lhs), truncated=str(partial), R_a=str(ra), D_times_inner_remainder_or_P=str(rb), required=str(ra-rb))
    true_value = ord_hist[2][0][0]
    old = cover(root,2,carry=False)[0]
    repaired = cover(root,2)[0]
    assert true_value <= repaired
    if G.name == 'C4':
        assert true_value == 2*p**6*(1-p)
        assert ord_hist[1][1][2] == 2*p**4*(1-p)
        assert old < true_value
    return dict(graph=G.name, p=str(p), edges=G.edges, max_order=depth, counts=stats,
                ordinary_order_two_origin=dict(exact=str(true_value), free_without_carry=str(old),
                                                free_with_carry=str(repaired)),sign_examples=witness)


def leading(d):
    # Check the final geometry in the minimum-length proof and the crude all-length bound.
    zero = (0,)*d
    nn = [tuple(s*int(i==j) for j in range(d)) for i in range(d) for s in (1,-1)]
    def neighbors(u):
        return {tuple(a+b for a,b in zip(u,e)) for e in nn}
    pairs = []
    for h,j in product(nn,repeat=2):
        if h == j:
            continue
        for c in neighbors(h) & neighbors(j) - {zero}:
            paths = (set(nn) & neighbors(c)) - {h}
            assert paths == {j}
            pairs.append((h,c,j))
    n = 2*d
    assert len(pairs) == n*(n-2)
    p = F(1,10**13)
    low = n*(n-2)*(1-p)**(7*n)
    upper = 3*2**11*(2*n)**7*p/(1-2*n*p)
    assert low > 287 and upper < 101
    return dict(d=d, ordered_squares=len(pairs), p=str(p),
                divided_by_p6=dict(actual_lower_integer=low.numerator//low.denominator,
                                   no_carry_upper_integer=-(-upper.numerator//upper.denominator)))


def main():
    square = [(0,1),(1,2),(2,3),(3,0)]
    deterministic = [Graph('K5',5,combinations(range(5),2)).certificates(),
                     Graph('K3,3',6,product(range(3),range(3,6))).certificates()]
    for rec in deterministic:
        for key in ['I','D','E','dir_prefix','dir_suffix','reselected_z']:
            assert rec['counts'][key]
    trials = [rational(Graph('C4',4,square),F(1,19)),
              rational(Graph('ladder',6,square+[(3,4),(4,5),(5,0)]),F(1,17)),
              rational(Graph('K4',4,combinations(range(4),2)),F(1,3)),
              rational(Graph('C6',6,[(i,(i+1)%6) for i in range(6)]),F(2,5))]
    def totals(lst):
        return sum((rec['counts'] for rec in lst),Counter())
    result = dict(critical_claim=False, sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                  path_constructions=deterministic, path_totals=totals(deterministic),
                  exact_probabilities=trials, probability_totals=totals(trials),
                  square_count_and_tail_arithmetic=[leading(d) for d in (9,10)],
                  scope='Finite graph checks. The infinite-lattice minimum-length argument and path count are proved separately in the review.')
    print(json.dumps(result,indent=2,sort_keys=True))


if __name__ == '__main__':
    main()
