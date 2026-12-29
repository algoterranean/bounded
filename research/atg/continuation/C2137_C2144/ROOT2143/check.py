from pathlib import Path
import importlib.util,sys,itertools,random
base=Path(__file__).resolve().parents[2]
p=base/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('raw2143',p);raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
sys.path.insert(0,str(base/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
rng=random.Random(2143)
def core(F):
 C=raw.parse(F);assert C is not None
 ss=set()
 for c in C:
  s=frozenset(c)
  if any((j,1-b) in s for j,b in s):continue
  ss.add(tuple(sorted(s)))
 names=sorted({j for c in ss for j,b in c});ix={j:k for k,j in enumerate(names)}
 K=raw.encode(tuple(sorted(tuple((ix[j],b) for j,b in c) for c in ss)))
 return K,names
def lift(F,K,names,a):
 assert raw.verify(K,a)
 w=[0]*raw.width(raw.parse(F))
 for j,b in zip(names,raw.unmark(a)):w[j]=b
 w=raw.mark(w);assert raw.verify(F,w);return w
def proj(F,K,names,w):
 assert raw.verify(F,w)
 a=raw.mark(tuple(w[j] for j in names));assert raw.verify(K,a);return a
def machine(q,yes):
 rows=[N.Row(s+1 if s+1<q else q if yes else q+1,(1,0,2,0,1,2,2,0,1,2,1))
  for s in range(q) for a in range(4) for W in itertools.product(range(3),repeat=5)]
 return N.serialize(rows,q,5)
def physical(E,F):
 q,r=N.parse(E,5);M=N.Machine(F,5,q,lambda s,a,w:r[N.scan_index(s,a,w)])
 R=[P.snap(M)]
 while M.s<q:M.step();R.append(P.snap(M))
 return R
def inflate(C,rep,top):
 out=[]
 for c in C:
  for _ in range(rep):
   z=[l for l in c for j in range(rng.randrange(1,4))];rng.shuffle(z);out.append(tuple(z))
 out.append(((top,0),(top,1)));rng.shuffle(out)
 return raw.encode(tuple(out))
cases=[(),((),),(((0,1),),),(((0,1),),((0,0),)),(((2,0),(0,1)),((1,1),)),
 (((2,0),(2,1)),((0,1),(0,1))),(((2,1),),((2,1),(2,0)))]
assertions=0;satc=unsatc=phys=wrong=0;max_raw=0;max_key=0;max_w=0
for C in cases:
 K0,_=core(raw.encode(C))
 for rep in (1,3,8,32):
  F=inflate(C,rep,5);K,names=core(F);assert K==K0
  max_raw=max(max_raw,len(F));max_key=max(max_key,len(K))
  vals=[raw.mark(a) for a in itertools.product((0,1),repeat=raw.width(raw.parse(K))) if raw.verify(K,raw.mark(a))]
  for a in vals:
   w=lift(F,K,names,a);assert proj(F,K,names,w)==a;assertions+=1;max_w=max(max_w,len(w))
  for a in itertools.product((0,1),repeat=raw.width(raw.parse(F))):
   w=raw.mark(a)
   if raw.verify(F,w):assert proj(F,K,names,w) in vals;assertions+=1
  yes=bool(vals);satc+=yes;unsatc+=not yes
  E=machine(1,yes);U=Q.mark((1,)*2);Fr=Q.unmark(bytearray(F))
  w=lift(F,K,names,vals[0]) if yes else None
  rec=P.build(E,Fr,physical(E,Fr),2,raw.unmark(w) if yes else None)
  z=Q.packet(rec)
  args=tuple(map(Q.wordnum,(E,U,bytearray(F),bytearray(),z)))
  assert Q.qnum(*args);phys+=1
  if yes:
   # Same true SAT raw with actual NO terminal and valid submitted raw witness must fail.
   Er=machine(1,False);r2=P.build(Er,Fr,physical(Er,Fr),2,None)
   assert not Q.qnum(*map(Q.wordnum,(Er,U,bytearray(F),bytearray(w),Q.packet(r2))));wrong+=1
print('canonical raw variants',satc+unsatc,'SAT',satc,'UNSAT',unsatc,'projection/lift',assertions,'actual Q packets',phys,'wrong NO rejects',wrong,'max raw/key/witness lengths',max_raw,max_key,max_w)
# Small finite discrepancy arithmetic; all counts represent common denominator.
cnt=0
for e,eta,w0,w1,h0,h1 in itertools.product(range(5),repeat=6):
 if w0<=e and w1<=e and h0<=w0+2*eta and h1<=w1+2*eta:
  assert w0+w1+h0+h1<=4*e+4*eta;cnt+=1
print('finite discrepancy mass controls',cnt)
# Paid saturation algebra for the proposed variable degree transport, not a native wrapper.
def pc(a,d,b):
 v=1
 for _ in range(d):v=min(b,v*a)
 return v
clock_controls=0
for a in range(2,6):
 for d in range(1,5):
  for L in range(1,5):
   for C in range(1,4):
    for T in (0,1,a**d):
     for S in (1,C*(T+a-2+L)**C):
      B=max(1,S,T)
      assert pc(a,d,B)>=T
      assert min(B,T+a-2+L)<=pc(a,d+L+2,B)
      assert pc(a,C*(d+L+3),B)>=S
      assert pc(a,C*(d+L+3),S)==S
      clock_controls+=1
print('paid internal clock algebra controls',clock_controls)
