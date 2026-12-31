"""Full actual relocated nonempty verifier tables and complete legal return controls.
No standard row premise is replaced by these finite runs in the PA theorem.
"""
from pathlib import Path
from itertools import product
import sys,hashlib
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
from full import Full,N
X=Full(); assert (X.q,N.width(X.q))==(2202,12)
def sid(t): return X.ids[('run',('verify',t))]
def tok(mode,sg=0,hit=0,cap=0,seen=1,k=0,val=0):return N.tok(mode,sg,hit,cap,seen,k,val)
def inside(hit,cap):return sid(tok('inside',hit=hit,cap=cap))
def outside(seen,cap):return sid(tok('outside',cap=cap,seen=int(seen or cap)))
print('inside hit/cap 00,01,10,11',*[inside(h,c) for h,c in product((0,1),repeat=2)])
print('outside seen/cap 00,01,10,11',*[outside(h,c) for h,c in product((0,1),repeat=2)])
# Outside (seen=false,cap=true) is unreachable in Full's BFS; alias the
# opening-state interface to outside(seen=true,cap=true). Opening on this
# unused combination has the identical physical open-token transition.
checks=set(); digest=hashlib.sha256()
def ck(s,a,tr,d,wr,mv,im):
    record=(s,a,tr,d,wr,mv,im)
    if record in checks:return
    checks.add(record)
    for w0,w1,w3,w4 in product(range(3),repeat=4):
       r=X.row(s,a,(w0,w1,tr,w3,w4))
       assert (r.dest,r.actions[2],r.actions[8],r.actions[5])==(d,wr,mv,im),record
       digest.update(bytes(N.bits(r.dest,12)))
       for v in r.actions:digest.update(bytes(N.bits(v,2)))
def token(s0,s1,s2,s3,a0,a1,a2,tr,mv,im):
    ck(s0,a0,tr,s1,tr,1,2);ck(s1,a1,tr,s2,tr,1,2);ck(s2,a2,tr,s3,tr,mv,im)
for seen,cap in product((0,1),repeat=2):
    se=int(seen or cap)
    x=outside(seen,cap);x1=sid(tok('outside',seen=se,cap=cap,k=1,val=0));x2=sid(tok('outside',seen=se,cap=cap,k=2,val=0))
    token(x,x1,x2,inside(0,cap),1,1,1,2,1,2)
for hit,cap,pos in product((0,1),repeat=3):
    s=inside(hit,cap);s1=sid(tok('inside',hit=hit,cap=cap,k=1,val=0));s2=sid(tok('inside',hit=hit,cap=cap,k=2,val=1))
    first=sid(tok('first',sg=pos,hit=hit,cap=cap));f1=sid(tok('first',sg=pos,hit=hit,cap=cap,k=1,val=1));f2=sid(tok('first',sg=pos,hit=hit,cap=cap,k=2,val=2))
    stroke=sid(tok('stroke',sg=pos,hit=hit,cap=cap));st1=sid(tok('stroke',sg=pos,hit=hit,cap=cap,k=1,val=1));st2=sid(tok('stroke',sg=pos,hit=hit,cap=cap,k=2,val=2))
    token(s,s1,s2,first,1,2,1 if pos else 2,2,1,2)
    token(first,f1,f2,stroke,2,1,1,2,2,2)
    for tr in (0,1):
       token(stroke,st1,st2,stroke,2,1,1,tr,2,2)
       capstate=sid(N.capcheck(int(hit or tr==pos),cap,1))
       token(stroke,st1,st2,capstate,2,1,2,tr,2,2)
    for j in (0,1):
       cp=sid(N.capcheck(j,cap,1))
       for a,tr in product(range(4),range(3)):
          rew=sid(N.rewind(0,j,int(cap or tr==2),1));ck(cp,a,tr,rew,tr,0,1)
       for c in (0,1):
          rew=sid(N.rewind(0,j,c,1))
          for a,tr in product(range(4),range(3)):
             ck(rew,a,tr,inside(j,c) if tr==2 else rew,tr,1 if tr==2 else 0,1)
    close2=sid(tok('inside',hit=hit,cap=cap,k=2,val=0))
    token(s,s1,close2,outside(1,cap) if hit else 228,1,1,2,2,1,2 if hit else 1)
for cap in (0,1):ck(outside(1,cap),3,2,2202 if cap else 228,2,1,1)
print('literal selected certificate rows',81*len(checks),'SHA',digest.hexdigest())
# Actual supplied verifier entry state, complete input and candidate tape.
# Cover every in-range assignment, including wrong-hit and too-long words,
# and additional too-short controls (latter are not covered by Lean).
forms=[[[x]] for x in product(range(3),(False,True))]
forms += [[list(c)] for c in product(list(product(range(3),(False,True))),repeat=2)]
forms += [[[x],[y]] for x,y in product(list(product(range(3),(False,True))),repeat=2)]
forms += [[[]],[[],[(0,True)]],[[(2,True)],[]]]
runs=yes=miss=long=short=steps=0
for clauses in forms:
 raw=tuple(N.encode_formula(clauses));maxname=max((j for c in clauses for j,p in c),default=-1)
 for width in range(5):
  for w in product((0,1),repeat=width):
   m=N.Machine(raw,5,X.q,X.row);m.s=outside(0,0);m.h=1;m.head=[1,2,0,3,4]
   m.tapes=[{1:2},{2:1},{0:2,**{j+1:v for j,v in enumerate(w)},width+1:2},{3:1},{4:2}]
   while m.s not in (228,X.q):m.step();assert m.t<=10*(len(raw)//3)+1
   assert tuple(m.tapes[2].get(p+1,0) for p in range(width))==w and m.tapes[2][0]==2 and m.tapes[2][width+1]==2
   ans=m.s==X.q;assert ans==N.raw_verify(raw,w)
   runs+=1;steps+=m.t;yes+=ans
   if width<=maxname:short+=1
   elif not all(any(w[j]==p for j,p in c) for c in clauses):miss+=1
   elif width!=maxname+1:long+=1
print('complete legal nonempty verifier entry fixtures',runs,'YES',yes,'wrong-hit in-range',miss,'all-hit too-long',long,'short controls',short,'physical rows',steps)
