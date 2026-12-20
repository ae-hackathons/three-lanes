"""Python 3.10+, exact integer tour tests. No third-party dependencies."""
from itertools import combinations_with_replacement, permutations
from math import lcm
from functools import lru_cache

def tour(d):
    n = len(d)
    @lru_cache(None)
    def solve(i, rest):
        if not rest:
            return d[i][0]
        best = 10**30
        mask = rest
        while mask:
            bit = mask & -mask
            mask -= bit
            j = bit.bit_length()-1
            best = min(best, d[i][j]+solve(j, rest-bit))
        return best
    cost = solve(0,(1<<n)-2)
    solve.cache_clear()
    return cost

def closure(d):
    for k,row in enumerate(d):
        for r in d:
            v = r[k]
            for j, w in enumerate(row):
                if v+w < r[j]:
                    r[j] = v+w
    return d

def cases(ms):
    scale = lcm(*ms)**2
    h = [scale//m for m in ms]
    V = [(i,j*h[i]) for i,m in enumerate(ms) for j in range(m+1)]
    def distance(p,q,mode):
        i,x = p
        j,y = q
        if i==j:
            return abs(x-y)
        z = [abs(x-y), x+y-2*x*y//scale, min(x+y,2*scale-x-y)][mode]
        return z+h[i]+h[j]
    opt = 4*scale+2*sum(h)
    for mode in range(3):
        d = [[distance(p,q,mode) for q in V] for p in V]
        assert closure([row[:] for row in d])==d
        assert tour(d)==opt
    # Each cross pair can close a spanning walk at the sharp threshold.
    count = 0
    for i,j,k in permutations(range(3)):
        for u in range(ms[i]+1):
            for v in range(ms[j]+1):
                x,y = u*h[i],v*h[j]
                if x>y:
                    continue
                P = [(j,t*h[j]) for t in range(v,-1,-1)]
                if u:
                    P += [(i,t*h[i]) for t in range(u)] + [(i,0)]
                P += [(k,t*h[k]) for t in range(ms[k]+1)]
                if v<ms[j]:
                    P += [(j,t*h[j]) for t in range(ms[j],v,-1)] + [(j,scale)]
                P += [(i,t*h[i]) for t in range(ms[i],u-1,-1)]
                assert set(P)==set(V)
                assert sum(distance(a,b,2) for a,b in zip(P,P[1:]))+distance(P[-1],P[0],0)==opt
                count += 1
    return count

def stretched(m):
    # Scale by 4m², eta=1/(2m). Only lane zero stretches.
    S = 4*m*m
    w = [4*m+2,4*m,4*m]
    arms = [3*m+2,4*m,4*m]
    n = 3*(m+1)
    d = [[0 if i==j else 10**9 for j in range(n)] for i in range(n)]
    for i in range(3):
        for t in range(m):
            a = i*(m+1)+t
            d[a][a+1] = d[a+1][a] = w[i]
        for j in range(3):
            if i!=j:
                for t in [0,m]:
                    d[i*(m+1)+t][j*(m+1)+t] = arms[i]+arms[j]
    closure(d)
    assert d[0][m]==S+2*m
    lp = m*sum(w)+2*sum(arms)
    assert lp==3*S+24*m+4
    assert tour(d)==lp+S

if __name__=='__main__':
    small = list(combinations_with_replacement(range(1,5),3))
    print('exact tours',3*len(small),'cross walks',sum(map(cases,small)))
    print('additional cross walks and tours with uneven spacing')
    print('walks',sum(cases(ms) for ms in [(1,2,6),(1,3,7),(2,3,6)]))
    for m in [3,4]:
        stretched(m)
    print('stability examples passed for m=3,4')
