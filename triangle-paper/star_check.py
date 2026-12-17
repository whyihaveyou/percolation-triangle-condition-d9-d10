"""Exhaust all labelled simple graphs on at most five vertices using integer weights.
Configurations of a given graph are grouped by their subset of open edges.
This is a finite test only. The proof for all degrees is in Section 7.
"""
import itertools, json
from fractions import Fraction as Q
if not __debug__:
    raise RuntimeError('Use python without -O')


def run(n):
    edges = list(itertools.combinations(range(n), 2))
    # Simultaneous graph and open-configuration enumeration by ternary digits.
    m = len(edges)
    groups = [[] for _ in range(2**m)]
    neighbours = [set() for _ in range(n)]
    for g in range(1 << m):
        for s in neighbours:
            s.clear()
        for i, (a, b) in enumerate(edges):
            if g & (1<<i):
                neighbours[a].add(b)
                neighbours[b].add(a)
        # Reuse connectivity for any graph with this open edge set.
        cells = [{i} for i in range(n)]
        for a, nb in enumerate(neighbours):
            for b in nb:
                if a < b:
                    c = cells[a] | cells[b]
                    for v in c:
                        cells[v] = c
        groups[g] = tuple(tuple(c) for c in cells)
    checks = 0
    eq = 0
    for g in range(1 << m):
        deg = [set() for _ in range(n)]
        for i, (a, b) in enumerate(edges):
            if g & (1<<i):
                deg[a].add(b)
                deg[b].add(a)
        k = bin(g).count('1')
        for p in (Q(0), Q(1,17), Q(1,2), Q(4,5), Q(1)):
            a, b = p.numerator, p.denominator
            weights = [a**j*(b-a)**(k-j) for j in range(k+1)]
            T = [[0]*n for _ in range(n)]
            o = g
            while True:
                w = weights[bin(o).count('1')]
                for i, c in enumerate(groups[o]):
                    for j in c:
                        T[i][j] += w
                if o == 0:
                    break
                o = (o-1) & g
            for i, nb in enumerate(deg):
                assert T[i][i] == b**k
                for j in range(n):
                    if i == j:
                        continue
                    lhs = (b*b+(len(nb)-1)*a*a)*T[i][j]
                    rhs = a*b*sum(T[y][j] for y in nb)
                    assert lhs <= rhs, (n,g,p,i,j)
                    checks += 1
                    eq += lhs == rhs
                    # On a connected tree the comparison is always an equality.
                    if k == n-1 and len(groups[g][0]) == n:
                        assert lhs == rhs
    return dict(vertices=n, graphs=2**m, graph_configuration_pairs=3**m,
                comparisons=checks, equalities=eq, strict=checks-eq)

if __name__ == '__main__':
    rows = [run(n) for n in range(2,6)]
    print(json.dumps(dict(critical_claim=False, scope='finite graphs only',
        parameters=['0','1/17','1/2','4/5','1'], rows=rows,
        totals={key:sum(row[key] for row in rows) for key in rows[0] if key!='vertices'}),indent=2))
