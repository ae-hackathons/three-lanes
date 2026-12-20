"""Standalone exact tests. Python 3.10+ with assertions on. No packages needed."""
from itertools import combinations, product
from collections import Counter,defaultdict
from random import Random

def parts(n,edges):
    c=list(range(n))
    for u,v in edges:
        x,y=c[u],c[v]
        if x!=y:c=[x if k==y else k for k in c]
    return c

def connected(n,edges):
    return len(set(parts(n,edges)))==1

def robust(n,E,S):
    return bool(S) and all(connected(n,(E[j] for j in S if j!=i)) for i in S)

def minimal(n,E):
    S=set(range(len(E)))
    assert robust(n,E,S)
    for i in reversed(range(len(E))):
        if robust(n,E,S-{i}):S.remove(i)
    return S

def reserve(n,E,S):
    pairs={}
    for e,f in combinations(sorted(S),2):
        c=parts(n,(E[i] for i in S-{e,f}))
        if len(set(c))>1:
            assert len(set(c))==2
            assert {j for j in S if c[E[j][0]]!=c[E[j][1]]}=={e,f}
            pairs[e,f]=pairs[f,e]=c
    R=set()
    for e in sorted(S):
        if not any((e,f) in pairs for f in R): R.add(e)
    forest=defaultdict(list)
    for e in R:
        u,v=E[e]
        forest[u].append((v,e));forest[v].append((u,e))
    owner={}
    def walk(u,back):
        for v,e in forest[u]:
            if e==back:continue
            assert e not in owner
            owner[e]=v
            walk(v,e)
    for v in range(n):
        if all(e not in owner for _,e in forest[v]):walk(v,None)
    assert set(owner)==R and len(set(owner.values()))==len(R)
    return owner,{e:next(pairs[e,f] for f in R if (e,f) in pairs) for e in S-R}

def matching_pool(aux,n):
    # Search a small uniform multiset. Edmonds guarantees a finite pool
    # but no bound of six is assumed in the proof.
    inc=defaultdict(list)
    for i,(x,y) in enumerate(aux):
        inc[x].append(i);inc[y].append(i)
    assert all(len(row)==3 for row in inc.values())
    def options(unseen,cap,forced):
        if not unseen:
            yield []
            return
        u=min(unseen)
        cand=[i for i in inc[u] if cap[i]==forced] or inc[u]
        for i in cand:
            if cap[i] and all(x in unseen for x in aux[i]):
                for tail in options(unseen.difference(aux[i]),cap,forced):
                    yield [i]+tail
    def cover(cap,k):
        if k==0:return []
        if max(cap)>k:return None
        for M in options(set(inc),cap,k):
            cnt=cap.copy()
            for i in M:cnt[i]-=1
            if max(cnt)>k-1:continue
            tail=cover(cnt,k-1)
            if tail is not None:return [M]+tail
    if n==25: # the subdivided Petersen test, six explicit perfect matchings
        pool=[]
        for I in combinations(range(15),5):
            if len({v for i in I for v in petersen()[i]})!=10:continue
            M=[2*i+t for i in I for t in (0,1)]
            used={v for j in M for v in aux[j]}
            for j,(u,v) in enumerate(aux[30:],30):
                if u in used or v in used:continue
                used.update((u,v));M.append(j)
            pool.append(M)
        for i in range(30,len(aux)):
            u,v=aux[i]
            if (v,u) not in aux:continue
            j=aux.index((v,u))
            if j<i:continue
            for k,M in enumerate([M for M in pool if i in M or j in M]):
                M.remove(i if i in M else j);M.append(i if k<2 else j)
        assert len(pool)==6
        assert Counter(i for M in pool for i in M)=={i:2 for i in range(len(aux))}
        for M in pool:assert Counter(v for i in M for v in aux[i])=={v:1 for v in inc}
        return pool
    for count in (1,2):
        pool=cover([count]*len(aux),count*3)
        if pool:
            assert Counter(i for M in pool for i in M)=={i:count for i in range(len(aux))}
            for M in pool:assert Counter(v for i in M for v in aux[i])=={v:1 for v in inc}
            return pool
    raise ValueError('No small matching pool found in this test')

def instance(n,E,rng,twists=None):
    S=minimal(n,E)
    owners,cuts=reserve(n,E,S)
    order=[[] for _ in range(n)]
    for e,(u,v) in enumerate(E):
        order[u].append(2*e);order[v].append(2*e+1)
    for row in order:rng.shuffle(row)
    def around(row):return zip(row,row[1:]+row[:1])
    def vertex(i):return E[i//2][i%2]
    links=[tuple(sorted((2*i+1,2*j),reverse=True)) for row in order for i,j in around(row)]
    if twists is None:twists=[rng.randrange(2) for _ in E]
    B=[[(4*e+b,4*e+2+(b^twists[e])) for b in (0,1)] for e in range(len(E))]
    paths={}
    for row in order:
        keep=[i for i in row if i//2 in S]
        for i,j in around(keep):
            k=row.index(i);path=[]
            while True:
                a,b=row[k],row[(k+1)%len(row)]
                path.append(tuple(sorted((2*a+1,2*b),reverse=True)))
                if b==j:break
                path.append((2*b,2*b+1))
                k=(k+1)%len(row)
            paths[i,j]=path
    aux=[(2*e,2*e+1) for e in sorted(S)]+list(paths)
    pool=matching_pool(aux,n)
    N=len(pool)
    # Desired bridge indices at sites. -1 means inactive.
    flags={i:[] for e in S for i in [2*e,2*e+1]}
    for M in pool:
        for k in M:
            x,y=aux[k]
            if k<len(S):flags[x].append(-1);flags[y].append(-1)
            else:
                flags[x].append(1^(twists[x//2]*(x%2)))
                flags[y].append(twists[y//2]*(y%2))
    for e,c in cuts.items():
        u,v=E[e]
        left,right=flags[2*e],flags[2*e+1]
        perm=[j for b in (-1,0,1) for j,t in enumerate(right) if t==b]
        loc=sorted(range(N),key=left.__getitem__)
        q=[perm[loc.index(i)] for i in range(N)]
        for i,row in flags.items():
            if c[vertex(i)]==c[v]:flags[i]=[row[j] for j in q]
        for g in S:
            assert all((x<0)==(y<0) for x,y in zip(flags[2*g],flags[2*g+1]))
    assert all(flags[e*2]==flags[e*2+1] for e in cuts)
    for row in flags.values():assert sorted(row)==[-1]*(N//3)+[0]*(N//3)+[1]*(N//3)
    # Positive integer edge prices. The two A edges together cost at most the B pair.
    W={link:rng.randint(1,20) for link in links}
    for e in range(len(E)):
        a,b,c,d=sorted(rng.randint(1,30) for _ in range(4))
        W[4*e,4*e+1]=a;W[4*e+2,4*e+3]=b
        W[B[e][0]]=c;W[B[e][1]]=d
    assert len(W)==6*len(E)
    size=4*len(E)
    total=Counter()
    lp2=sum(W.values())+sum(W[e] for e in links)
    erased=0
    for t in range(N):
        tour=Counter()
        for (i,j),path in paths.items():
            d=flags[i][t]==(1^(twists[i//2]*(i%2)))
            assert d==(flags[j][t]==twists[j//2]*(j%2))
            for edge in path:tour[edge]+=1+int(d)
        dropped=[]
        for e in S:
            i,j=2*e,2*e+1
            x,y=flags[i][t],flags[j][t]
            choice=y if owners.get(e)==E[e][0] else x
            if choice>=0:tour[B[e][choice]]+=1
            for k in [i,j]:
                if flags[k][t]==choice:tour[2*k,2*k+1]+=1
                else:dropped.append(vertex(k))
        assert len(set(dropped))==len(dropped)
        erased+=len(dropped)
        for e in sorted(S):
            if flags[2*e][t]!=-1:continue
            c=parts(size,(a for a in tour if tour[a]))
            if c[4*e]!=c[4*e+2]:
                for i in [4*e,4*e+2]:tour[i,i+1]-=1
                tour.update(B[e])
        assert min(tour.values())>=0
        assert connected(size,(a for a in tour if tour[a]))
        deg=Counter(v for edge in tour.elements() for v in edge)
        assert len(deg)==size and all(d%2==0 for d in deg.values())
        total.update(tour)
    assert all(3*total[e]==4*N for e in links)
    assert 3*sum(total[e]*W[e] for e in W)<=2*N*lp2
    for e in range(len(E)):
        sq=[(4*e,4*e+1),(4*e+2,4*e+3)]+B[e]
        assert 3*sum(total[t]*W[t] for t in sq)<=2*N*sum(W[t] for t in sq)
    return N,erased

def petersen():
    return [(i,(i+1)%5) for i in range(5)]+[(i,i+5) for i in range(5)]+[(i+5,(i+2)%5+5) for i in range(5)]

def tests():
    rng=Random(4321)
    count=walks=omits=0
    def run(n,E,bits=None):
        nonlocal count,walks,omits
        a,b=instance(n,E,rng,bits)
        count+=1;walks+=a;omits+=b
    for n in range(3,6):
        edges=list(combinations(range(n),2))
        for k in range(n,len(edges)+1):
            for E in combinations(edges,k):
                if robust(n,E,set(range(k))):run(n,E)
    theta=[(i,j) for i in [0,1] for j in [2,3,4]]
    for bits in product(range(2),repeat=6):run(5,theta,bits)
    for n in range(2,13):
        run(n,[(i,i+1) for i in range(n-1)]*2)
        run(n,[(i,(i+1)%n) for i in range(n)]+[(0,0)])
    sub=[link for i,(a,b) in enumerate(petersen()) for link in [(a,i+10),(i+10,b)]]
    for _ in range(12):run(25,sub)
    print(count,'networks,',walks,'connected even walks,',omits,'omissions')
if __name__=='__main__':tests()

def barrier():
    P=petersen()
    # No Hamiltonian cycle. An omitted matching would have to be perfect.
    for M in combinations(P,5):
        if len(set(v for e in M for v in e))==10:
            assert not connected(10,(e for e in P if e not in M))
    sockets=[v for e in P if 0 in e for v in e if v]
    G=[(9*i+u-1,9*i+v-1) for i in range(4) for u,v in P if u*v]
    ports=[iter(sockets) for _ in range(4)]
    for i,j in combinations(range(4),2):
        G.append((9*i+next(ports[i])-1,9*j+next(ports[j])-1))
    assert Counter(x for e in G for x in e)=={i:3 for i in range(36)}
    cuts=0
    for pair in combinations(G,2):
        assert connected(36,(e for e in G if e not in pair))
        cuts+=1
    print('36 vertices,',len(G),'edges,',cuts,'edge-pair deletions passed')
if __name__=='__main__':barrier()
