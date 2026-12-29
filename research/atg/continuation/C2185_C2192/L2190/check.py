"""Literal finite-key excision compiler using exact historical native rows.
No target execution on solved branch; fallback uses paid supplied old rows."""
from pathlib import Path
import itertools,sys
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
sys.path.insert(0,str(root/'C1505_C1512/A1510'))
import closure2sat as raw
p=root/'C2153_C2160/L2158/check.py'
env={'__file__':str(p)}
exec(p.read_text().split('def validate(F):')[0],env)
normalize=env['normalize']
F0=bytes(raw.encode(()))
K=[bytes(raw.encode(tuple(sorted((((0,b),(1,0)),((0,b),(1,1))))))) for b in (0,1)]
FU=bytes(raw.encode(((),)))
Fother=bytes(raw.encode((((0,1),(2,0)),((1,1),(2,1)))))
for F in [F0,FU,Fother]+K:assert bytes(normalize(F,count=False)[0])==F
D={F0:tuple(),K[0]:(0,0),K[1]:(1,0),FU:None}
assert Fother not in D
for F,a in D.items():
 width=raw.width(raw.parse(F));W=[w for w in itertools.product((0,1),repeat=width) if Q.val(F,raw.mark(w))]
 assert bool(W)==(a is not None)
 if a is not None:assert a in W

def compile(E,dictionary):
 ep=N.parse(E,5);old_q,old_rows=ep
 exact={tuple(Q.unmark(F)):a for F,a in dictionary.items()}
 prefixes=sorted({p[:i] for p in exact for i in range(len(p)+1)},key=lambda x:(len(x),x))
 ids={p:i+1 for i,p in enumerate(prefixes)}
 rew=len(prefixes)+1;offset=rew+1;q=offset+old_q
 rows=[]
 def mapstate(s):return offset+s if s<old_q else q+(s-old_q)
 for state in range(q):
  if state>=offset:
   rows.extend(N.Row(mapstate(r.dest),r.actions)
       for r in old_rows[(state-offset)*972:(state-offset+1)*972]);continue
  for a in range(4):
   for w in itertools.product(range(3),repeat=5):
    if state==0:dest,move=ids[()],2
    elif state==rew:dest,move=(offset,1) if a==0 else (rew,0)
    else:
     prefix=prefixes[state-1]
     if a in (1,2):
      nxt=prefix+(a-1,)
      dest,move=(ids[nxt],2) if nxt in ids else (rew,0)
     elif a==3 and prefix in exact:
      dest,move=q+(exact[prefix] is None),1
     else:dest,move=rew,0
    rows.append(N.Row(dest,tuple(w)+(move,)+(1,)*5))
 return N.serialize(rows,q,5),offset,mapstate

def rawmachine(E,F,parsed):
 q,rows=parsed;f=Q.unmark(F)
 return N.Machine(f,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
def until(M,stop):
 R=[P.snap(M)]
 while M.s not in stop:M.step();R.append(P.snap(M))
 return R
def packed(E,U,F,w,a,R,ep):
 c=P.build(E,Q.unmark(F),R,len(Q.unmark(U)),a)
 z=bytes(Q.packet(c));assert Q.qcheck(E,U,F,w,z,ep)
 return z,c

# Target's actual execution contains potentially hidden earlier computation;
# this chosen finite fixture encodes three branch bits and always says YES.
bits=(1,0,1);m=len(bits);old_q=2*(m+1)
old=[]
for s in range(old_q):
 i,b=divmod(s,2);dest=2*(i+1)+(b^bits[i]) if i<m else old_q
 old.extend([N.Row(dest,(0,0,0,0,0,1,1,1,1,1,1))]*972)
E=N.serialize(old,old_q,5);ep=N.parse(E,5)
EE,off,ms=compile(E,D);eep=N.parse(EE,5);q=eep[0]
U=Q.mark((1,)*3);UU=Q.mark((1,)*5)
steps=packedbits=direct=0;skip_records=[]
for F,a in D.items():
 w=raw.mark(a) if a is not None else raw.mark((0,1))
 R=until(rawmachine(EE,F,eep),{off,q,q+1})
 assert R[-1][1] in (q,q+1) and all(row[1]<off for row in R[:-1])
 z,c=packed(EE,UU,F,w,a,R,eep)
 assert c.yes==(a is not None) and c.t<=len(Q.unmark(F))+2
 direct+=1;steps+=c.t;packedbits+=len(z);skip_records.append(z)
# A target answer on the unresolved F is paid; regenerate wrapper from
# supplied exact old rows without executing the target inside the wrapper.
a=(1,1,0);w=raw.mark(a);assert Q.val(Fother,w)
R=until(rawmachine(E,Fother,ep),{old_q,old_q+1})
z,c=packed(E,U,Fother,w,a,R,ep)
pre=until(rawmachine(EE,Fother,eep),{off,q,q+1})
assert pre[-1][1]==off
t0=pre[-1][0]
def mapped(row):
 t,s,h,H,C=row
 return (t+t0,ms(s),h,H,C)
assert mapped(R[0])==pre[-1]
lifted=pre+[mapped(row) for row in R[1:]]
Z,C=packed(EE,UU,Fother,w,a,lifted,eep)
actual=until(rawmachine(EE,Fother,eep),{q,q+1})
assert actual==lifted and C.yes and C.t==t0+c.t
assert t0<=2*(len(Q.unmark(Fother))+2)
steps+=C.t+c.t;packedbits+=len(Z)+len(z)
# The direct prefix no longer reaches any target state, hence its wrapper
# history has no target penultimate branch information.
print('compiled states',q,'direct excised',direct,'actual packed packets',direct+2,'steps',steps,'packed bits',packedbits,'fallback prefix',t0,'old target',c.t)

def short_dict(L):
 out={}
 for n in range(L+1):
  for bits in itertools.product((0,1),repeat=n):
   F=bytes(raw.mark(bits));C=raw.parse(F)
   if C is None:out[F]=None;continue
   Nvars=raw.width(C);assert Nvars<=n
   out[F]=next((a for a in itertools.product((0,1),repeat=Nvars)
                if Q.val(F,raw.mark(a))),None)
 return out
# Exact bounded-length table covers every marked word up to 6 raw bits.
# Tiny diagnostic cap, selected independently of elapsed or target answers.
S=short_dict(6);assert len(S)==127 and S[F0]==() and S[FU] is None
ES,os,ms2=compile(E,S);esp=N.parse(ES,5);qs=esp[0]
for F in [F0,FU,bytes(raw.mark((1,0,1)))]:
 a=S[F];w=raw.mark(a) if a is not None else raw.mark((1,))
 R=until(rawmachine(ES,F,esp),{os,qs,qs+1})
 z,c=packed(ES,UU,F,w,a,R,esp)
 assert c.yes==(a is not None) and all(row[1]<os for row in R[:-1])
 steps+=c.t;packedbits+=len(z)
print('short-table marked raws',len(S),'short-table states',qs,'additional actual Q',3,
      'all steps',steps,'all packed bits',packedbits)
