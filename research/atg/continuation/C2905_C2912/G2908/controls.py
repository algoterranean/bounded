"""Physical source multiplicity nullification and local valuation normalization barrier."""
from pathlib import Path
import sys,itertools,collections
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2001_C2008/G2004')]
import packed_q as Q
N=Q.N
def canon(c):return tuple(sorted(set(c)))
def encode(rows):return N.encode_formula(tuple(tuple((abs(l)-1,int(l>0)) for l in c) for c in rows))
def sat(rows,a):return all(any(bool(a[abs(l)-1])==(l>0) for l in c) for c in rows)
def threshold(ids,c):
    # little endian ids, exact CNF for binary tag <c
    n=len(ids)
    if c==1<<n:return []
    if c==0:return [()]
    assert 0<c<1<<n
    bits=[(c>>i)&1 for i in range(n)]
    eq=tuple(ids[i] if not bits[i] else -ids[i] for i in range(n))
    rows=[canon(eq)]
    for i in range(n):
        if not bits[i]:
            rows.append(canon(tuple(ids[j] if not bits[j] else -ids[j] for j in range(i+1,n))+(-ids[i],)))
    return rows
for n in range(1,7):
    for c in range(1,1<<n|1): # through 2^n−? include cap separately
        if c>1<<n:continue
        for t in range(1<<n):
            assert sat(threshold(list(range(1,n+1)),c),[(t>>i)&1 for i in range(n)])==(t<c)
# Actual source A with projected witness z for a fixed genuine raw key (z1∨z2).
A=[(1,2),(-3,1)]  # third hidden variable
F=[(1,2)]  # unchanged raw queried target; width 2
base_counts=collections.Counter(a[:2] for a in itertools.product((0,1),repeat=3) if sat(A,a))
def pad(A,n,M0,M1):
    l=max(M0,M1).bit_length();ids=list(range(n+1,n+1+l))
    # trigger first projected coordinate z1. t<M0 if z1=0, t<M1 if z1=1.
    B=A+[canon((1,*c)) for c in threshold(ids,M0)]+[canon((-1,*c)) for c in threshold(ids,M1)]
    # all tag bits occur, even if cap=full power; tautological rows preserve width.
    B += [(i,-i) for i in ids]
    return B,n+l
def hist(Fraw):
    code=N.serialize((N.Row(1,(0,)*5+(1,)*6),)*972,1,5)
    q,tab=N.parse(code,5);M=N.Machine(Fraw,5,q,lambda s,a,w:tab[N.scan_index(s,a,w)])
    snaps=[Q.snap(M)];M.step();snaps.append(Q.snap(M))
    return code,snaps
keys=valid=invalid=0
for M0,M1 in [(2,3),(4,4),(12,12),(6,9)]:
    B,w=pad(A,3,M0,M1);Braw=encode(B);counts=collections.Counter();code,rows=hist(Braw)
    Freal=encode(F)
    for a in itertools.product((0,1),repeat=w):
        b=sat(B,a)
        assert N.raw_verify(Braw,a)==b
        if b:
            z=a[:2];assert N.raw_verify(Freal,z);counts[z]+=1
            # genuine old Q packet for every actual prior YES witness; record its
            # real first terminal and witness bits, not a synthetic hidden count.
            rec=Q.build(code,Braw,rows,1,a)
            assert Q.check_q(code,Q.mark(Braw),Q.mark([1]),Q.mark(()),rec)
            valid+=1
        else:invalid+=1
    assert counts=={z:k*(M1 if z[0] else M0) for z,k in base_counts.items()}
    assert set(counts)==set(base_counts)
    for a in itertools.product((0,1),repeat=3):
        if sat(A,a):
            assert sat(B,a+(0,)*(w-3))
            keys+=1
    if M0==M1==12:
        assert all(c%4==c%3==0 for c in counts.values())
        assert all(c*c%16==c*c%9==0 for c in counts.values())
    print('actual same projection',dict(counts),'padding factors',M0,M1,'raw length',len(Braw))
# Affine count shift: projector z=1 fixed, selector b picks ordinary F branch
# or always-available default tag branch of size c. No new circuit auxiliaries.
def shift(F,n,c):
    z=1;b=2;ids=list(range(3,n+3));l=c.bit_length()
    tags=list(range(n+3,n+3+l))
    rows=[(z,)]+[canon((b,*[ids[abs(x)-1] if x>0 else -ids[abs(x)-1] for x in clause])) for clause in F]
    rows += [(-b,-i) for i in ids]+[(b,-i) for i in tags]
    rows += [canon((-b,*clause)) for clause in threshold(tags,c)]
    rows += [(i,-i) for i in ids+tags]
    return rows,n+l+2
def v2(k):
    assert k>0
    return (k & -k).bit_length()-1
countchecks=shiftchecks=shiftQ=0
for F0,n in [([(1,2),(-1,2)],2), ([(1,),(-1,)],1), ([],2), ([(1,2)],2)]:
    truth=sum(sat(F0,a) for a in itertools.product((0,1),repeat=n));r=0
    for k in range(n+1):
        c=(1<<k)-r;B,w=shift(F0,n,c);Braw=encode(B);ct=0
        for a in itertools.product((0,1),repeat=w):
            b=sat(B,a);assert N.raw_verify(Braw,a)==b
            if b:
                assert a[0]==1;ct+=1
            countchecks+=1
        assert ct==truth+c
        a=(1,1)+(0,)*(w-2);assert N.raw_verify(Braw,a)
        code,rows=hist(Braw);rec=Q.build(code,Braw,rows,1,a)
        assert Q.check_q(code,Q.mark(Braw),Q.mark([1]),Q.mark(()),rec);shiftQ+=1
        if v2(ct)>=k+1:r+=1<<k
        assert r==truth%(1<<(k+1));shiftchecks+=1
    assert r==truth
    print('singleton projection #SAT bit recovery',truth,'iterations',n+1)
print('physical same-key valid Q',valid,'invalid source assignments',invalid,'canonical extensions',keys)
print('shift raw count/Val checks',countchecks,'valuation bit recoveries',shiftchecks,'actual default Q',shiftQ)
