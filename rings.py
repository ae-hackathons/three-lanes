"""Exact integer DP on the support. No predicted ratio enters the optimizer."""
from itertools import product
from functools import lru_cache

pairs = list(product(range(3),repeat=2))

@lru_cache(None)
def components(size,edges,keep):
    group=list(range(size))
    for x,y in edges:
        a,b=group[x],group[y]
        group=[a if j==b else j for j in group]
    visible=[group[i] for i in keep]
    if set(visible)!=set(group):
        return None
    return tuple(visible.index(j) for j in visible)

@lru_cache(None)
def tiles(m):
    # 0 indicates one missing step, every remaining step doubled.
    # All such positions have identical endpoint parity and connectivity.
    out={p:{} for p in pairs}
    for left,right in product(pairs,repeat=2):
        for a,b in pairs:
            for rails in pairs:
                deg=[left[i]+a+rails[i] for i in range(2)]+[right[i]+b+rails[i] for i in range(2)]
                if any(j%2 for j in deg):
                    continue
                # A completely isolated endpoint cannot be part of a
                # connected final state. Extra doubled stubs are leaves.
                edges=tuple((i,i+2) for i in range(2) if rails[i])
                if a: edges+=((0,1),)
                if b: edges+=((2,3),)
                cost=2*(a+b)+sum(m*j if j else 2*(m-1) for j in rails)
                key=(right,edges)
                out[left][key]=min(out[left].get(key,10**20),cost)
    return out

@lru_cache(None)
def append(state,left,edges):
    # retain first left ports and last right ports
    E=tuple(enumerate(state))+tuple((i+2,i+4) for i in range(2) if left[i])
    E+=tuple((i+4,j+4) for i,j in edges)
    return components(8,E,(0,1,6,7))

def minimize(n,m,step,bridge):
    best=10**20
    for first in pairs:
        dp={}
        for (r,edges),cost in tiles(m)[first].items():
            state=components(4,edges,(0,1,2,3))
            val=cost*step+sum(r)*bridge
            dp[r,state]=min(dp.get((r,state),best),val)
        for _ in range(1,n):
            nxt={}
            for (l,state),v in dp.items():
                for (r,edges),cost in tiles(m)[l].items():
                    part=append(state,l,edges)
                    if part is not None:
                        k=r,part
                        val=v+cost*step+sum(r)*bridge
                        if val<min(nxt.get(k,10**20),best):nxt[k]=val
            dp=nxt
        for (r,state),v in dp.items():
            if r!=first:continue
            edges=tuple(enumerate(state))+tuple((i,i+2) for i in range(2) if first[i])
            if components(4,edges,(0,)) is not None:best=min(best,v)
    return best

def check():
    total=0
    for n in range(3,14):
        for m in (2,3,4,7,11,32):
            scale=n-2
            for delta in (-1,0,1):
                excess=n*m+delta
                got=minimize(n,m,scale,2*scale+excess)
                expect=min(n*(3*m+4)*scale+n*excess,
                           n*(2*m+4)*scale+2*(n-1)*excess)
                assert got==expect,(n,m,got,expect)
                total+=1
    print(total,'exact support optima including 66 sharp ratios')

if __name__=='__main__':check()
