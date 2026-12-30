"""Piecewise literal-coordinate source compiler, exact actual arithmetic
and raw marked SAT controls. Fixed paid width W, no free hidden witness search."""
from itertools import product
from pathlib import Path
import importlib.util,random
P=Path(__file__).resolve().parents[2]
sp=importlib.util.spec_from_file_location('prior',P/'C2641_C2648/G2644/controls.py')
old=importlib.util.module_from_spec(sp);sp.loader.exec_module(old)

# Lit=(index or -1, negation/known value), little-endian.
def con(n,W):return [(-1,n>>i&1) for i in range(W)]
def ident(W):return [(i,0) for i in range(W)]
def val(l,z):return (0 if l[0]<0 else z>>l[0]&1)^l[1]
def number(e,z):return sum(val(l,z)<<i for i,l in enumerate(e))
def compatible(p,z):return all(z>>i&1==b for i,b in p.items())
def constrain(p,l,b):
    i,s=l
    if i<0:return p if s==b else None
    b^=s
    if i in p:return p if p[i]==b else None
    return p|{i:b}
def constrain_each(p,pairs):
    for l,b in pairs:
        p=constrain(p,l,b)
        if p is None:return None
    return p
def flip(l):return (l[0],l[1]^1)
def succ(e,p):
    for k in range(len(e)):
        # Honest carry uses low ones, at first zero stop. Reject overflow.
        q=constrain_each(p,[(l,1) for l in e[:k]]+[(e[k],0)])
        if q is not None:yield [flip(l) for l in e[:k+1]]+e[k+1:],q
def length(e,p):
    W=len(e)
    for k in range(W+1):
        q=constrain_each(p,[(l,0) for l in e[k:]]+([(e[k-1],1)] if k else []))
        if q is not None:yield con(k,W),q
def right(e,s):return (e[s:]+con(0,len(e)))[:len(e)]
def left(e,s):return (con(0,s)+e)[:len(e)]
def short(e,p,b,S):
    assert b<1<<S
    for low in range(1<<S):
        q=constrain_each(p,[(l,low>>i&1) for i,l in enumerate(e[:S])])
        if q is None:continue
        v=low+b
        lowbits=con(v,S)
        if v>>S:
            for hi,r in succ(e[S:],q):yield lowbits+hi,r
        else:yield lowbits+e[S:],q
def outs(e,p):
    inds=sorted({i for i,s in e if i>=0 and i not in p})
    ans=[]
    for bits in product((0,1),repeat=len(inds)):
        z=sum(b<<i for i,b in (p|dict(zip(inds,bits))).items())
        ans.append(number(e,z))
    assert len(ans)==1<<len(inds)
    assert len(set(ans))==len(ans) # each surviving coordinate appears
    return set(ans),len(inds)
def exact(branches,W,actual):
    for z in range(1<<W):
        b=[number(e,z) for e,p in branches if compatible(p,z)]
        want=actual(z)
        assert b==([] if want is None else [want]),(z,b,want)
    for e,p in branches:
        assert outs(e,p)[0]=={number(e,z) for z in range(1<<W) if compatible(p,z)}

cases=checks=paths=pruned=0
for W in range(2,9):
    M=1<<W; e=ident(W)
    for s in range(W+2):
        # Paid left shift: symbolic zero truncation but eligibility independently checked.
        assert all(number(right(e,s),z)==z>>s for z in range(M))
        assert all(number(left(e,s),z)==((z<<s)&(M-1)) for z in range(M))
        checks+=2*M
    for f,actual in [(succ,lambda z:None if z+1==M else z+1),(length,lambda z:z.bit_length())]:
        br=list(f(e,{})); exact(br,W,actual); cases+=1;checks+=M;paths+=len(br)
    for S in range(1,min(4,W)+1):
        for b in range(1<<S):
            br=list(short(e,{},b,S));exact(br,W,lambda z:None if z+b>=M else z+b)
            cases+=1;checks+=M;paths+=len(br)
    # Actual composition with branching at succ,len and short add; right shift
    # (known constant). Output image exactly verified against all original z.
    br=[]
    for a,p in succ(e,{}):
        for l,q in length(a,p):
            for r,t in short(right(l,1),q,1,1):br.append((r,t))
    exact(br,W,lambda z:None if z+1==M else ((z+1).bit_length()>>1)+1)
    cases+=1;checks+=M;paths+=len(br)
print('exact native arithmetic symbolic cases',cases,'whole-input checks',checks,'actual branch paths',paths)

# Actual source same-witness vs some-witness. Each formula from old marked
# suite uses direct generation of actual D gates. Try a fixed paid source
# that after a D-side demand transforms z to low bit / short add / length;
# accept candidate only if ordinary W. This is a restricted source slice,
# not a claim these transforms win on arbitrary F.
W=4; E=ident(W); rawrows=valid=successful=changed=outputs_test=gatechecks=0
B=[('identity',[(E,{})],lambda z:z),('len',list(length(E,{})),int.bit_length),
   ('succ',list(succ(E,{})),lambda z:None if z==15 else z+1),
   ('msp',[(right(E,1),{})],lambda z:z>>1),
   ('plus1',list(short(E,{},1,1)),lambda z:None if z==15 else z+1),
   ('low1',[(E[:1]+con(0,3),{})],lambda z:z&1)]
def bits(n):return tuple(n>>i&1 for i in range(W))
for F in old.Fs:
    f=old.raw(F);dc=old.Dcode(f)
    zvalid=[z for z in range(16) if old.W(f,bits(z))]; valid+=len(zvalid)
    for name,br,fn in B:
        # Candidate enumeration does NOT require z to be satisfying;
        # all accepted candidate outputs independently verified on real W.
        cand=set()
        for e,p in br:cand.update(outs(e,p)[0])
        for w in cand:
            outputs_test+=1
            ok=old.W(f,bits(w))
            assert old.gate_val(dc,old.x1+bits(w))==ok;gatechecks+=1
        direct=[w for z in zvalid if (w:=fn(z)) is not None and old.W(f,bits(w))]
        if direct:
            assert all(w in cand for w in direct);successful+=1
            changed+=any(fn(z) is not None and fn(z)!=z and old.W(f,bits(fn(z))) for z in zvalid)
    rawrows+=1
assert changed>0
print('actual raw rows',rawrows,'valid original witnesses',valid,
      'slice succeeds on some genuine z',successful,'some-witness changed hidden',changed,
      'physical gate checks on independently enumerated outputs',gatechecks)

# Explicit many-witness separation: tautological CNF pays 4 variables;
# source len changes the hidden bits, but every output is a genuine witness.
F=[frozenset((i,-i)) for i in range(1,5)]; f=old.raw(F)
assert all(old.W(f,bits(z)) for z in range(16))
br=list(length(E,{})); cand=set().union(*(outs(e,p)[0] for e,p in br))
assert cand=={0,1,2,3,4}
assert len(cand)<16 and all(old.W(f,bits(w)) for w in cand)
print('tautological verified witnesses 16; exact len image',sorted(cand), 'rank=0 each branch; same-hidden recovery impossible')
