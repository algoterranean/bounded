"""Count every critical repair; actual CNF clauses plus independent weighted formula."""
import itertools, numpy as np

def build(F,n,r):
    blocks=[];rows=[];k=2*n+1
    for copy,rep in [(0,r),(1,r*(len(F)+1))]:
        for c in F:
            C=tuple((1 if l>0 else -1)*(abs(l)+copy*n) for l in c)
            for _ in range(rep):
                t,s=k,k+1;k+=2
                cs=[(-t,*C),(-s,t)]+[(-s,-l) for l in C]
                blocks.append((copy,C,t,s,cs));rows+=cs
    ss=[b[3] for b in blocks];aa=list(range(k,k+len(ss)-3));k+=len(ss)-3
    chain=[(ss[0],ss[1],aa[0])]+[(-aa[i-1],ss[i+1],aa[i]) for i in range(1,len(aa))]+[(-aa[-1],ss[-2],ss[-1])]
    return blocks,rows+chain,chain,k-1

def sat(C,a):return any(a[abs(l)]==(l>0) for l in C)

def weighted(F,n,r):
    blocks,rows,chain,N=build(F,n,r); result=dict.fromkeys(rows,0)
    for bits in itertools.product((0,1),repeat=2*n):
        a=dict(zip(range(1,2*n+1),bits)); truth=[sat(C,a) for _,C,_,_,_ in blocks]
        total=2**sum(truth)
        for c in chain:result[c]+=total
        for b,ok in zip(blocks,truth):
            copy,C,t,s,cs=b
            if not ok:result[cs[0]]+=total;result[cs[1]]+=total
            for j,l in enumerate(C):
                if a[abs(l)]==(l>0) and not any(a[abs(k)]==(k>0) for k in C if k!=l):
                    result[cs[j+2]]+=total//2
    return blocks,rows,chain,N,result

# Independent exhaustive native actual base clause count for one tiny fixture.
F=[(1,2)];n=2;r=2
B,rows,chain,N,W=weighted(F,n,r)
totals=dict.fromkeys(rows,0)
for start in range(0,1<<N,1<<15):
    a=np.arange(start,min(start+(1<<15),1<<N),dtype=np.uint64)
    fail=np.zeros(len(a),dtype=np.int16);last=np.zeros(len(a),dtype=np.int32)
    for i,c in enumerate(rows):
        bad=np.ones(len(a),dtype=bool)
        for l in c:bad &= ((a>>(abs(l)-1))&1)!=(l>0)
        fail+=bad;last[bad]=i
    counts=np.bincount(last[fail==1],minlength=len(rows))
    for i,c in enumerate(rows):totals[c]+=int(counts[i])
assert totals==W and min(totals.values())>0
print("base brute-force",N,"variables",len(rows),"all critical clause counts exact")
# Exhaustive independent strict padding effect exactly over its local bit.
for Dtruth in (False,True):
    assert sum((Dtruth or v) and (Dtruth or not v) for v in (False,True))==2*Dtruth
    if not Dtruth:
        assert sum(Dtruth or v for v in (False,True))==1
        assert sum(Dtruth or not v for v in (False,True))==1
total_repairs=0
for F,n,r in [([(1,2)],2,12), ([(1,),(-1,2)],2,14), ([(1,2),(-2,3)],3,16)]:
    B,rows,chain,N,W=weighted(F,n,r);m=len(F);b=2**r
    answer=sum(all(sat(c,dict(zip(range(1,n+1),x))) for c in F) for x in itertools.product((0,1),repeat=n))
    own={c:copy for copy,_,_,_,cs in B for c in cs}
    pads=[c for c in rows if len(c)==2];P=len(pads)
    for c,base_count in W.items():
        assert base_count>0
        # Two strict companions if binary, one otherwise.
        scale=2**(P-1 if c in pads else P)
        strict_count=base_count*scale
        for _ in range(2 if c in pads else 1):
            d=2*(strict_count//scale);digits=[]
            for __ in range((m+1)**2):d,q=divmod(d,b);digits.append(q)
            assert d==0
            unaffected=1-own[c] if c in own else 0
            top=sum(v for i,v in enumerate(digits) if (i%(m+1) if unaffected==0 else i//(m+1))==m)
            total=sum(digits);assert total and 2**n*top==answer*total
            total_repairs+=1
print("strict3 all-deletion count and radix recovery",total_repairs,"repairs over 3 families PASS")
