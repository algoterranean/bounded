"""Finite tests of fixed-length numeric half/bit occupancy criterion."""
import itertools as it, random
def capacity(L,P,B):
    layers={l:[v for v,a in enumerate(L) if a==l] for l in set(L)}
    if layers.get(0)!=[0] or layers.get(1)!=[1]:return None
    vals={0:0,1:1}
    if any(v in B and B[v]!=vals[v] for v in (0,1)):return None
    if any(v in P and P[v]!=0 for v in (0,1)):return None
    for l in sorted(layers):
        if l<2:continue
        G={};F=[]
        for v in layers[l]:
            if v in P:
                p=P[v]
                if L[p]!=l-1:return None
                G.setdefault(p,[]).append(v)
            else:F.append(v)
        fixed={};flex=[]
        for group in G.values():
            if len(group)>2:return None
            if len(group)==2:
                x,y=group
                if x in B and y in B and B[x]==B[y]:return None
                e=B[x] if x in B else 1-B[y] if y in B else 0
                fixed[x]=e;fixed[y]=1-e
            else:
                v=group[0]
                if v in B:fixed[v]=B[v]
                else:flex.append(v)
        for v in F:
            if v in B:fixed[v]=B[v]
            else:flex.append(v)
        ca=1<<(l-2); n0=sum(e==0 for e in fixed.values());n1=len(fixed)-n0
        if n0>ca or n1>ca or n0+n1+len(flex)>2*ca:return None
        r=min(len(flex),ca-n0)
        for j,v in enumerate(flex):fixed[v]=int(j>=r)
        used=set()
        for p,group in G.items():
            for v in group:
                vals[v]=2*vals[p]+fixed[v]
                assert vals[v] not in used
                used.add(vals[v])
        for v in F:
            a=(1<<(l-1))+fixed[v]
            while a in used:a+=2
            assert a<1<<l
            vals[v]=a;used.add(a)
    return vals
def validate(vals,L,P,B):
    return len(set(vals.values()))==len(L) and vals[0]==0 and vals[1]==1 and all(vals[i].bit_length()==l for i,l in enumerate(L)) and all(vals[v]//2==vals[p] for v,p in P.items()) and all(vals[v]%2==e for v,e in B.items())
def exhaustive(L,P,B):
    groups={l:[v for v,a in enumerate(L) if a==l] for l in set(L)}
    lists=[]
    for l,g in groups.items():
        nums=range(1<<(l-1),1<<l) if l else [0]
        lists.append([dict(zip(g,p)) for p in it.permutations(nums,len(g))])
    for row in it.product(*lists):
        vals={v:a for block in row for v,a in block.items()}
        if validate(vals,L,P,B):return vals
    return None
def main():
    rng=random.Random(572);sat=0;linked=0
    for _ in range(1200):
        L=[0,1]+[2]*rng.randrange(4)+[3]*rng.randrange(6)
        P={};B={}
        for v,l in enumerate(L):
            if rng.random()<.45:
                opts=[p for p,j in enumerate(L) if j==max(0,l-1)] or [0]
                P[v]=rng.choice(opts if rng.random()<.9 else list(range(len(L))))
            if rng.random()<.6:B[v]=rng.randrange(2)
        a=capacity(L,P,B);b=exhaustive(L,P,B)
        assert (a is None)==(b is None),(L,P,B,a,b)
        if a is not None:assert validate(a,L,P,B);sat+=1;linked+=len(P)
    assert capacity([0,1,3,3,3,3],{},dict.fromkeys((2,3,4),0)|{5:1}) is None
    print('L572 numeric occupancy controls 1200 finite fragments',sat,'realizable',linked,'recorded half links in realized assignments; parity-capacity obstruction passed')
if __name__=='__main__':main()
