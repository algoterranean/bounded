from pathlib import Path
from itertools import product
from fractions import Fraction
import sys,random
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2249_C2256/D2250'))
from hybrid import Q, C, basis, state_layers, statesig, coord_setup, middle, restore, decode, dotcols
from trellis import repair
N=Q.N;P=Q.P
def mark(x):return bytes(Q.mark(x))
def raw(cs):return mark(N.encode_formula(tuple(cs)))
def pay(m):return [((i,0),(i,1)) for i in range(m)]
def rank(L):return len(basis(L))
def jvals(L,order):
 cols=tuple(L[i] for i in order);r=rank(cols)
 return [rank(cols[:t])+rank(cols[t:])-r for t in range(len(cols)+1)]
def join(L,E,s):return tuple(x|(y<<s) for x,y in zip(L,E))
rng=random.Random(2262);ranks=slices=rows=repairs=midchecks=0
for m in range(1,7):
 for _ in range(20):
  s=rng.randrange(m+1);e=rng.randrange(1,4)
  L=tuple(rng.randrange(1<<s) for _ in range(m));E=tuple(rng.randrange(1<<e) for _ in range(m))
  seed=tuple(rng.randrange(2) for _ in range(m));b=dotcols(L,seed)
  J=join(L,E,s);d=rank(J)-rank(L)
  order=list(range(m));rng.shuffle(order);order=tuple(order)
  old=jvals(L,order);new=jvals(J,order)
  assert all(abs(x-y)<=d for x,y in zip(old,new));ranks+=len(old)
  cs=[tuple((rng.randrange(m),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(1,5))]
  F=raw(cs+pay(m))
  oldwords=[u for u in product((0,1),repeat=m) if dotcols(L,u)==b]
  groups={}
  for u in oldwords:groups.setdefault(dotcols(E,u),[]).append(u)
  assert len(groups)==1<<d and len(set(map(len,groups.values())))==1
  good=lambda u:bool(Q.val(F,mark(u)))
  gs={y:sum(good(u) for u in A) for y,A in groups.items()}
  assert max(Fraction(gs[y],len(A)) for y,A in groups.items()) >= Fraction(sum(gs.values()),len(oldwords))
  slices+=len(groups);rows+=1
  if not sum(gs.values()):continue
  y=max(gs,key=lambda y:Fraction(gs[y],len(groups[y])))
  tgt=b|(y<<s)
  # Actual deterministic trellis with enough old clause budget + d.
  d0=coord_setup(F,L,b,order)
  d0rev=coord_setup(F,L,b,order[::-1])
  old_budget=max(max(x+k for x,k in zip(d0[3],d0[4])),max(x+k for x,k in zip(d0rev[3],d0rev[4])))
  out,w,_=repair(F,J,tgt,s+e,old_budget+d,order)
  assert out=='yes' and Q.val(F,w) and dotcols(E,Q.unmark(w))==y;repairs+=1
  # One old accepting exterior pair, condition on a good exact point
  # slice, then substitute NEW refined state representatives.
  a=m//3;end=2*m//3
  v=next(u for u in groups[y] if good(u))
  pre=tuple(v[i] for i in order[:a]);rev=tuple(v[i] for i in order[end:][::-1])
  fw=state_layers(F,J,tgt,order,old_budget+d);bw=state_layers(F,J,tgt,order[::-1],old_budget+d)
  ps=statesig(F,J,tgt,order,pre);rs=statesig(F,J,tgt,order[::-1],rev)
  pre2=fw[a][ps];rev2=bw[m-end][rs]
  for z in product((0,1),repeat=end-a):
   x=list(v);q=list(v)
   for i,u in zip(order[a:end],z):x[i]=q[i]=u
   for i,u in zip(order[:a],pre2):q[i]=u
   for i,u in zip(order[end:][::-1],rev2):q[i]=u
   assert (good(x) and dotcols(J,x)==tgt)==(good(q) and dotcols(J,q)==tgt)
   midchecks+=1
print('random actual point refinement',rows,'rank cut checks',ranks,'equal-size slices',slices,'real trellis repairs',repairs,'paired middle equivalence',midchecks)
# Actual forcing both ends and expensive middle, D2250 architecture.
h=18;m=4*h+1;s=h;z=3*h
left=list(range(h));xs=list(range(h,2*h));ys=list(range(2*h,3*h));right=list(range(3*h+1,4*h+1))
F=raw([((i,1),) for i in left+right]+[((x,1),(y,1),(z,1)) for x,y in zip(xs,ys)]+pay(m))
L=[0]*m
for i,(x,y) in enumerate(zip(xs,ys)):L[x]=L[y]=1<<i
L=tuple(L);order=tuple(range(m));E=tuple(int(i in (left[0],z)) for i in range(m));J=join(L,E,s);d=rank(J)-rank(L)
assert d==1
# Old exposed B is entire affine line {0,1}; y=0 forces z=1
# once the actual left unit has set its bit to 1. No B descriptor needed.
old=coord_setup(F,L,0,order);new=coord_setup(F,J,0,order)
assert max(old[3][t]+old[4][t] for t in range(h+1))==0
assert max(new[3][t]+new[4][t] for t in range(h+1))<=1
assert max(new[3][t]+new[4][t] for t in range(m-h,m+1))<=1
r0,st0=decode(F,L,0,s,order,(1,)*m,0);assert r0 is not None
r1,st1=decode(F,J,0,s+1,order,(0,)*m,1);assert r1 is not None
assert dotcols(E,Q.unmark(r1))==0 and Q.val(F,r1)
# Two actual genuine native YES records with same elapsed sign trace
# and clock; point refinement need not reproduce original witness.
Ecode=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(Ecode,5);clock=Q.mark((1,))
Mach=N.Machine(Q.unmark(F),5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
hist=[P.snap(Mach)];Mach.step();hist.append(P.snap(Mach))
z0=bytes(Q.packet(P.build(Ecode,Q.unmark(F),hist,1,Q.unmark(r0))))
z1=bytes(Q.packet(P.build(Ecode,Q.unmark(F),hist,1,Q.unmark(r1))))
assert Q.qcheck(Ecode,clock,F,b'',z0,ep) and Q.qcheck(Ecode,clock,F,b'',z1,ep)
assert Q.fields(z0)[:-1]==Q.fields(z1)[:-1] and z0!=z1
print('actual 73-bit forced-end point refinement, overlap1, old/outside0 new<=1, 2 native Q bits',len(z0)+len(z1), 'chosen cuts',st1['a'],st1['e'])
