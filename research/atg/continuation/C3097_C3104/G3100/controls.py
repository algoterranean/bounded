"""Actual alias-dependent native Q histories with invariant canonical summaries."""
from pathlib import Path
import sys,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
def core(b):return tuple(N.encode_formula([[(0,b)]]))
C=[core(True),core(False)]
# Two literal core signs, then alias-specific trailing fresh-variable
# tautology clauses. Every genuine alias assignment projects to core.
def alias(i,k):
    assert k>=0
    return tuple(N.encode_formula([[(0,i==0)]]+ [[(j,True),(j,False)] for j in range(1,k+1)]))
def lift(i,k,w):return tuple(w)+(0,)*k
def proj(w):return tuple(w[:1])
for i,k in itertools.product(range(2),range(4)):
    F=alias(i,k)
    for w in itertools.product((0,1),repeat=1+k):
        assert N.raw_verify(F,w)==N.raw_verify(C[i],proj(w))
    assert N.raw_verify(F,lift(i,k,(1-i,)))
# Concrete fixture canonical router: actual raw unit sign occurs at j,
# fixed initial raw prefix; subsequent alias suffix consumed entirely.
j=next(i for i,(x,y) in enumerate(zip(*C)) if x!=y)
assert C[0][:j]==C[1][:j]
nxt=1
def new():
 global nxt
 s=nxt;nxt+=1;return s
pre=[new() for _ in range(j+1)]
scans=[new(),new()]
tails=[new(),new()]
# One private paired F1 end-switch; other physical row remains fixed.
if nxt%2:new()
cont,tramp=new(),new()
assert cont%2==0 and tramp==cont+1
q=nxt+1
if q%2:q+=1
stay=(0,)*5+(1,)*6;move=(0,)*5+(2,)+(1,)*5;zero=(0,)*5
rows=[N.Row(q+1,stay)]*(q*N.SCAN_D)
def put(s,a,d,act):rows[N.scan_index(s,a,zero)]=N.Row(d,act)
put(0,0,pre[0],move)
for h,b in enumerate(C[0][:j]):put(pre[h],b+1,pre[h+1],move)
for i in range(2):
 put(pre[-1],C[i][j]+1,scans[i],move)
 for b in range(2):put(scans[i],b+1,scans[i],move)
 put(scans[i],3,tails[i],stay)
put(tails[0],3,q,stay) # core0 already genuine YES
put(tails[1],3,cont,stay);put(tramp,3,q,stay)
idx=N.scan_index(tails[1],3,zero)
bitpos=q+1+idx*(N.width(q)+22)+N.width(q)-1
def E():return N.serialize(rows,q,5)
old=E();assert old[bitpos]==0
def run(i,k,submitted,stored):
 F=alias(i,k);e=E();p=N.parse(e,5);assert p
 q0,tab=p
 M=N.Machine(F,5,q0,lambda s,a,w:tab[N.scan_index(s,a,w)])
 H=[Q.snap(M)]
 while M.s<q:
  M.step();H.append(Q.snap(M));assert M.t<len(F)+q+2
 yes=M.s==q
 z=Q.build(e,F,H,3,lift(i,k,stored) if yes else None)
 ok=Q.check_q(e,Q.mark(F),Q.mark([1]*3),Q.mark(submitted),z,p)
 assert ok==(yes or not N.raw_verify(F,submitted))
 return z,ok
def summary(i,z):
 # canonical key and actual sign, projected canonical selected witness
 return (C[i],z.yes,proj(Q.unmark(z.assignment)) if z.yes else ())
def W1():
 # Actual code-dependent irrelevant tautology suffix.
 k=2 if E()[bitpos] else 0
 return 0,k,lift(0,k,(0,))
def W2(s,z):
 # Canonical query factor only through invariant summary of actual z1.
 i=1 if s[1] and s[2]==(1,) else 0
 # Irrelevant raw alias descriptor depends on changing physical receipt.
 k=3 if z.n>len(C[0]) else 1
 # This candidate is genuinely valid on core1, thus false NO before repair.
 return i,k,lift(i,k,(1-i,))
i,k,w=W1();z1,ok=run(i,k,w,(1,));assert z1.yes and ok
s1=summary(i,z1);i2,k2,w2=W2(s1,z1);assert i2==1
z2,ok=run(i2,k2,w2,(0,));assert not z2.yes and not ok
# Private F1 end-tail patch justified by actual valid prior challenge.
assert N.raw_verify(alias(i2,k2),w2)
put(tails[1],3,tramp,stay);now=E()
assert [j for j,(a,b) in enumerate(zip(old,now)) if a!=b]==[bitpos]
i,k,w=W1();z1b,ok=run(i,k,w,(1,));assert z1b.yes and ok
assert z1b!=z1 and z1b.n!=z1.n and z1b.t!=z1.t
assert summary(i,z1b)==s1
i2b,k2b,w2b=W2(summary(i,z1b),z1b);assert i2b==i2 and k2b!=k2
z2b,ok=run(i2b,k2b,w2b,(0,));assert z2b.yes and ok
# Prior NO invalidity condition factors through canonical core candidate.
# Verify exact status condition for both varying aliases with opposite bit.
for k in (k2,k2b):assert not N.raw_verify(alias(1,k),lift(1,k,(1,)))
print('actual alias native q',q,'prior YES raw lengths',z1.n,z1b.n,'elapsed',z1.t,z1b.t,
      'same canonical key/sign/projected witness',summary(i,z1b)==s1,
      'second raw lengths',z2.n,z2b.n,'signs',[(z1.yes,z2.yes),(z1b.yes,z2b.yes)],
      'native Q checks',4,'exhaustive alias witness projections',sum(2**(k+1) for k in range(4))*2)
