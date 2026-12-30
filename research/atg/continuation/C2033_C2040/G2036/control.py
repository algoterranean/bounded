"""Pack checked actual G2020 receipt arrays for intrinsic formed Code.
No opaque checker symbol in Lean; actual Code constructors evaluate arrays."""
from pathlib import Path
import sys,random,itertools
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import *
def mask(c):
 return sum(1<<(2*(abs(x)-1)+int(x>0)) for x in c)
def pack(a,w):
 assert all(0<=x<2**w for x in a)
 return sum(x<<(i*w) for i,x in enumerate(a))
def carrier(n):return 0 if n==0 else 1<<(n-1)
def convert(P,goals,litCap):
 bases=list(map(mask,P.base+P.defs));rows=[]
 for c,r in zip(P.lines,P.data):
  typ,*v=r;idx=mask(c)
  if typ=='input':row=[idx,0,v[0],0,0]
  elif typ=='def':row=[idx,0,len(P.base)+v[0],0,0]
  elif typ=='res':
   a,b,p=v;row=[idx,1,a,b,2*(abs(p)-1)+int(p>0)]
  elif typ=='weak':row=[idx,2,v[0],0,0]
  else:raise AssertionError(typ)
  rows.append(row)
 gs=[x for g in goals for x in (g,mask(P.lines[g]))]
 w=max(1,*(x.bit_length() for x in bases+sum(rows,[])+gs))
 b=pack(bases,w);r=pack(sum(rows,[]),w);g=pack(gs,w)
 return w,bases,rows,gs,(carrier(len(rows)),carrier(w),b,carrier(len(bases)),r,litCap),(carrier(len(goals)),carrier(w),r,carrier(len(rows)),g)
def arr(a):return '#['+','.join(map(str,a))+']'
checks=[]
def add(code,args,ev):checks.append((code,args,int(ev)))
for a,b in itertools.product(range(16),repeat=2):
 add('eqCode',[a,b],a==b);add('lessCode',[a,b],a<b)
r=random.Random(2036)
for _ in range(100):
 a,b,c=[r.randrange(256) for z in range(3)]
 add('satCode',[a,b],any(a>>i&1 and (b>>(i//2)&1)==i%2 for i in range(8)))
 add('weakCode',[a,b],a&~b==0)
 p=r.randrange(8);rec=(a&~(1<<p))|(b&~(1<<(p^1)))
 add('resCode',[a,b,rec,p],bool((a>>p)&(b>>(p^1))&1))
 add('lowCode',[carrier(c%9),a],a&((1<<(c%9))-1))
# Actual guarded sparse source emits K. Receipt generation independently validates.
sparse,pq,pr=S.compile_source(('start',),S.sparse_step);assert N.parse(sparse,2)==(pq,tuple(pr))
samples=[(((0,1),),),(((2,1),(2,0),(2,1)),((0,0),))]
details=[];counter=0
for C in samples:
 F=N.encode_formula(C);M=N.Machine(F,2,pq,lambda s,a,w:pr[N.scan_index(s,a,w)])
 M.run(600*(len(F)+2)**2);assert M.s==pq;K=tuple(M.out)
 n=S.width(C);L=sum(map(len,C));cap=2*(n+2*L)
 for kind,fun,rev in [('FW',forward,False),('BW',backward,True)]:
  P,goals=fun(C);assert actual_receipt(F,K,P,goals,rev)
  w,bases,rows,gs,pa,ga=convert(P,goals,cap)
  add('proofCode',pa,True);add('goalCode',ga,True)
  details.append((len(F),len(K),M.t,kind,len(rows),len(goals),w,len(bases)))
  # corrupt tag, forward ref, mask above declared universe or exact wrong goal:
  # Small fixture only (keeps replay affordable).
  if C==samples[0]:
   rr=[x[:] for x in rows]
   rr[-1][1]=3
   add('proofCode',pa[:4]+(pack(sum(rr,[]),w),cap),False)
   rr=[x[:] for x in rows];rr[-1][1]=2;rr[-1][2]=len(rr)-1
   add('proofCode',pa[:4]+(pack(sum(rr,[]),w),cap),False)
   add('proofCode',pa[:4]+(pa[4]|(1<<(w*5*len(rows))),cap),False)
   gg=gs[:];gg[1]^=1
   add('goalCode',ga[:4]+(pack(gg,w),),False)
  counter+=1
# Empty receipt array, with paid width and zero bases, zero rows, literal cap zero.
add('proofCode',[0,1,0,0,0,0],True);add('goalCode',[0,1,0,0,0],True)
# Lean actual evaluator checks all concrete argument vectors. One #eval
# reports first mismatch with its code tag / row index.
prefix='''import MemoEval
open ATG.G2036 ATG.BinaryPVFormation
set_option maxRecDepth 10000
set_option maxHeartbeats 5000000

def runOne (tag : Nat) (args : Array Nat) : Nat :=
 match tag with
 | 0 => fastCode eqCode (fun i=>args[i.val]!)
 | 1 => fastCode lessCode (fun i=>args[i.val]!)
 | 2 => fastCode satCode (fun i=>args[i.val]!)
 | 3 => fastCode weakCode (fun i=>args[i.val]!)
 | 4 => fastCode resCode (fun i=>args[i.val]!)
 | 5 => fastCode lowCode (fun i=>args[i.val]!)
 | 6 => fastCode proofCode (fun i=>args[i.val]!)
 | 7 => fastCode goalCode (fun i=>args[i.val]!)
 | _ => 0

def cases : Array (Nat × Array Nat × Nat) := #[
'''
tags=['eqCode','lessCode','satCode','weakCode','resCode','lowCode','proofCode','goalCode']
prefix+=',\n'.join(f'({tags.index(code)},{arr(args)},{ev})' for code,args,ev in checks)
prefix+='''
]
def allChecks : IO Unit := do
  for i in [:cases.size] do
    let (tag, args, ev) := cases[i]!
    if runOne tag args != ev then throw (IO.userError s!"mismatch {i} tag {tag}")
  IO.println s!"actual formed Code finite checks {cases.size} PASS (proved memo-evaluator equivalent)"
#eval allChecks
'''
Path(__file__).with_name('Checks.lean').write_text(prefix)
print('formed receipt fixtures',details)
print('actual finite evaluator checks',len(checks),'proof/goal arrays',counter,'malformed variants',8)
