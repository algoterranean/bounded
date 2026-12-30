"""Actual self-observed dictionary counter with periodic easy fallback.
Toy invertible map only; no cryptographic claim from finite controls."""
from pathlib import Path
from itertools import product
from math import log2
C=Path(__file__).resolve().parents[2]
p=C/'C2273_C2280/ROOT2279/control.py';env={'__file__':str(p)}
exec(p.read_text().split('rng=random.Random(2279)')[0],env)
Q,N,P=map(env.get,('Q','N','P'))

tau=tuple(N.encode_formula((((0,0),(0,1)),)))
# Fixed true key for every nonempty tau repetition with width-one witness.
def match_tau(F):return bool(F) and len(F)%len(tau)==0 and F==tau*(len(F)//len(tau))
def tau_prefix(F):return F==tuple(tau[i%len(tau)]for i in range(len(F)))
def compile_union(B):
 # Explicit native trie OR periodic fallback. Distinct fixed length keys
 # get distinct prefixes; unused fallback phase states always allocated.
 prefixes=sorted({()}|{F[:j] for F in B for j in range(len(F)+1)},key=lambda x:(len(x),x))
 ids={p:j+1 for j,p in enumerate(prefixes)}
 T0=1+len(prefixes);q=T0+len(tau)
 S={j:p for p,j in ids.items()};rows=[]
 for s in range(q):
  for a in range(4):
   if s==0:dest=ids[()] if a==0 else q+1
   elif s in S:
    p=S[s]
    if a==3:dest=q if p in B or match_tau(p) else q+1
    elif a in (1,2):
     pp=p+(a-1,)
     if pp in ids:dest=ids[pp]
     elif tau_prefix(pp):dest=T0+len(pp)%len(tau)
     else:dest=q+1
    else:dest=q+1
   else:
    pos=s-T0
    if a==3:dest=q if pos==0 else q+1
    elif a in (1,2):dest=T0+(pos+1)%len(tau) if a-1==tau[pos] else q+1
    else:dest=q+1
   for w in product(range(3),repeat=5):
    rows.append(N.Row(dest,tuple(w)+(2,)+(1,)*5))
 E=N.serialize(rows,q,5);assert E.index(0)==q and N.parse(E,5)==(q,tuple(rows))
 return E,q,tuple(rows)
def run(E,q,rs,F,assignment,challenge):
 M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
 H=[P.snap(M)]
 while M.s<q:
  M.step();H.append(P.snap(M));assert M.t<=len(F)+2
 z=Q.packet(P.build(E,F,H,1,assignment))
 c=Q.mark(challenge)
 ok=Q.qcheck(E,Q.mark((1,)),Q.mark(F),c,z,(q,rs))
 return H[-1][1]==q,z,ok

# Toy three-bit Toffoli permutation; actual preimage raw CNF given output y.
# y1,y2 are fixed and thus first-bit nonlinear equation specializes to unit.
def f(x):return (x[0]^(x[1]&x[2]),x[1],x[2])
def raw_preimage(y):
 b=(y[0]^(y[1]&y[2]),y[1],y[2])
 return tuple(N.encode_formula(tuple(((i,a),)for i,a in enumerate(b))))
def xof(t):return tuple((t>>i)&1 for i in range(3))
checks=0
for i in range(8):
 x=xof(i);F=raw_preimage(f(x))
 for j in range(8):
  w=xof(j);assert N.raw_verify(F,w)==(f(w)==f(x));checks+=1
print('toy actual preimage raw witness bijection cells',checks,flush=True)

# Distinct toy x values at fresh actual q indices; the table is a diagnostic
# fixed finite function, not a real PRF. Counter read from actual E header.
B={};prior=[];full=bits=neg=positive=0
# Select one finite toy schedule indexed by genuine q at each stage.
# Chosen inputs are fixed distinct values, not computed by secure PRF.
toy_indexed={};offline={}
for t in range(4):
 q0=1+len({()}|{F[:j] for F in offline for j in range(len(F)+1)})+len(tau)
 x0=xof((3*t+1)%8)
 assert q0 not in toy_indexed
 toy_indexed[q0]=x0
 offline[raw_preimage(f(x0))]=x0
for t in range(4):
 E,q,rs=compile_union(B);assert q==E.index(0) and (not prior or q>prior[-1])
 prior.append(q)
 # Generator's fixed lookup reads actual serialized q.
 x=toy_indexed[E.index(0)];F=raw_preimage(f(x));assert F not in B
 assert N.raw_verify(F,x)
 yes,z,ok=run(E,q,rs,F,None,x);assert not yes and not ok
 assert Q.qcheck(E,Q.mark((1,)),Q.mark(F),b'',z,(q,rs))
 full+=1;bits+=len(z);neg+=1
 # Genuine easy fallback still answers arbitrarily padded tau keys.
 F_easy=tau*(t+1)
 yes,z,ok=run(E,q,rs,F_easy,(1,),(0,));assert yes and ok
 full+=1;bits+=len(z);positive+=1
 B[F]=x
 # Rebuild actual code with known witness and show old promoted keys accepted.
 E2,q2,rs2=compile_union(B);assert q2>q
 yes,z,ok=run(E2,q2,rs2,F,x,x);assert yes and ok
 full+=1;bits+=len(z);positive+=1
 # Actual replay on multiple prior keys, cheap row execution and Q check one.
 for F0,w0 in B.items():
  assert N.raw_verify(F0,w0)
 print('fresh actual q index',q,'known keys after promotion',len(B),'new q',q2,'raw preimage bits',len(F),flush=True)
print('seed-blind toy dictionary+real periodic fallback counters',prior,'actual packets',full,'NO with valid challenge rejected',neg,'YES passing',positive,'bits',bits,flush=True)
# Constraint on canonical collision: any true prior lifted candidate is
# a preimage of the fresh y. Enumerate all y and all promoted witnesses.
collisions=0
for j in range(8):
 y=f(xof(j));F=raw_preimage(y)
 for k in range(8):
  x=xof(k)
  if N.raw_verify(F,x):assert f(x)==y;collisions+=1
print('actual canonical collision/preimage transport diagnostic valid lifts',collisions,flush=True)
