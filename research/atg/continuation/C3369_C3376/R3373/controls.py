"""Historical inversion-prefix raw and exact signed Q controls.
Toy many-to-one source; no cryptographic or actual global O claim.
"""
from pathlib import Path
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

# Deliberately many-to-one: for each pair retain AND, never individual bits.
def eval_inv(x):
    m=len(x)
    yy=tuple(x[j]&x[j+1] for j in range(0,m-1,2))
    if m%2:yy+= (x[-1],)
    return yy,tuple(x)+tuple(x[j]&x[j+1] for j in range(0,m-1,2))

def query(m,y,prefix):
    C=[];outs=[]
    for k,j in enumerate(range(0,m-1,2)):
        z=m+k
        for a,b in product((0,1),repeat=2):
            C.append([(j,1-a),(j+1,1-b),(z,a&b)])
        outs.append(z)
    if m%2:outs.append(m-1)
    C += [[(i,v)]for i,v in zip(outs,y)]
    C += [[(j,0),(j,1)]for j in range(m)]
    C += [[(i,v)]for i,v in enumerate(prefix)]
    return N.encode_formula(C)

def zero_query(m,y,p,i):return query(m,y,p[:i]+(0,))
def actual_w(x):return eval_inv(x)[1]

steps=positives=neg=goodlast=badlast=none_last=badpaths=0
for m in range(2,7):
    allx=list(product((0,1),repeat=m));images={}
    for x in allx:images.setdefault(eval_inv(x)[0],[]).append(x)
    for y,inv in images.items():
        for p in allx:
            for i in range(m):
                if p[i]==0:continue
                # Check representative planted lifts for each zero-child
                # prefix in this arbitrary sign path.
                F=zero_query(m,y,p,i)
                for z in inv:
                    expect=z[:i+1]==p[:i]+(0,)
                    accept=N.raw_verify(F,actual_w(z))
                    assert accept==expect
                    positives+=int(accept);neg+=int(not accept);steps+=1
            if p in inv: continue
            badpaths+=1
            js=[i for i in range(m) if p[i]==0]
            k=js[-1] if js else -1
            cand=[z for z in inv if z[:k+1]==p[:k+1]]
            if k<0: none_last+=1
            if not cand:
                assert k>=0
                F=zero_query(m,y,p,k)
                assert all(not N.raw_verify(F,actual_w(z)) for z in allx)
                badlast+=1;continue
            # Any genuine last positive witness yields a concrete later NO.
            goodlast+=1
            for w in cand:
                i=next(i for i in range(m) if p[i]!=w[i])
                assert i>k and p[i]==1 and w[i]==0
                F=zero_query(m,y,p,i)
                assert N.raw_verify(F,actual_w(w))
print('actual raw greedy-prefix Val comparisons/accept/reject',steps,positives,neg)
print('noninvertible paths / lastYES witnessed / impossible lastYES / noYES',badpaths,goodlast,badlast,none_last)

# An actual q=3 native mod3 scanner, with sign after full raw scan;
# different unit-prefix lengths yield mixed signs in one fixed source.
q=3
rows=[]
for s in range(q):
    for a in range(4):
        for _ in range(3**5):
            if a==0:r=N.Row(0,(0,)*5+(2,)+(1,)*5)
            elif a==3:r=N.Row(q if s==0 else q+1,(0,)*5+(1,)+(1,)*5)
            else:r=N.Row((s+1)%3,(0,)*5+(2,)+(1,)*5)
            # raw lengths are multiples of3; instead count one-bits:
            if a in (1,2):r=N.Row((s+int(a==2))%3,(0,)*5+(2,)+(1,)*5)
            rows.append(r)
E=N.serialize(rows,q,5);P=N.parse(E,5);assert P is not None
def run(F,record=False):
    M=N.Machine(F,5,q,lambda s,a,W:P[1][N.scan_index(s,a,W)])
    H=[Q.snap(M)] if record else None
    while M.s<q:
        M.step()
        if record:H.append(Q.snap(M))
    assert M.t==len(F)+2
    return M.s==q,H
native_paths=chosen_no=chosen_yes=chosen_false=0
for m in (2,3,4,5):
    allx=list(product((0,1),repeat=m));seen=set()
    for planted in allx:
        y,_=eval_inv(planted)
        if y in seen:continue
        seen.add(y)
        p=()
        for i in range(m):
            F=query(m,y,p+(0,))
            yes,_=run(F)
            p+=(0 if yes else 1,)
        native_paths+=1
        inv=[x for x in allx if eval_inv(x)[0]==y]
        if p in inv:continue
        ks=[i for i in range(m) if p[i]==0];k=ks[-1] if ks else -1
        cand=[x for x in inv if x[:k+1]==p[:k+1]]
        if not cand:
            assert k>=0
            F=zero_query(m,y,p,k)
            yes,H=run(F,True);assert yes
            rec=Q.build(E,F,H,1,actual_w(planted))
            assert not Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark(()),rec,P)
            chosen_false+=1;continue
        w=cand[0]
        if k>=0:
            F=zero_query(m,y,p,k)
            yes,H=run(F,True);assert yes
            rec=Q.build(E,F,H,1,actual_w(w))
            assert Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark(()),rec,P)
            chosen_yes+=1
        i=next(i for i in range(m) if p[i]!=w[i])
        F=zero_query(m,y,p,i)
        yes,H=run(F,True);assert not yes
        rec=Q.build(E,F,H,1,())
        assert N.raw_verify(F,actual_w(w))
        assert not Q.check_q(E,Q.mark(F),Q.mark((1,)),Q.mark(actual_w(w)),rec,P)
        chosen_no+=1
print('same native source paths / lastYES passing Q / firstDiff NO blocked / falseYES rejected',native_paths,chosen_yes,chosen_no,chosen_false,'codebits',len(E))
# Exact tautological raw header encoding for the variable-degree timing
# reduction. Two opposite x0 literals, first sign carries each source bit.
enc=0
for n in range(0,8):
    for x in product((0,1),repeat=n):
        F=N.encode_formula([[(0,1),(0,0)]]+[[(0,b),(0,1-b)]for b in x])
        assert len(F)==24*(n+1) and N.raw_verify(F,(0,)) and N.raw_verify(F,(1,))
        ts=[Q.val(F[i:i+3])for i in range(0,len(F),3)]
        assert tuple(int(ts[8*j+1]==2)for j in range(1,n+1))==x
        enc+=1
print('actual tautological raw source-codec roundtrips',enc)
