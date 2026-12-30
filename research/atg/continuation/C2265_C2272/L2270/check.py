from pathlib import Path
from itertools import product
import sys
root=Path(__file__).resolve().parents[2]
src=root/'C2225_C2232/A2229/check.py'
D={'__file__':str(src)}
exec(src.read_text().split('for m in (2,4,8):')[0],D)
# Explicit historical original outer Q and raw resolution syntax.
sys.path.insert(0,str(root/'C2009_C2016/G2012'))
import outer as Q
N=Q.N;P=Q.P
sys.path.insert(0,str(root/'C2209_C2216/Z2211'))
import closure as C
def mark(x):return bytes(Q.mark(x))
def unary(x):return b'\x01'*x+b'\x00'
def readu(x,i):
 j=i
 while i<len(x) and x[i]==1:i+=1
 if i==len(x):raise ValueError('unterminated unary index')
 return i-j,i+1
def receipt(ops):
 s=b''
 for op in ops:
  typ,*a=op
  s+=bytes(Q.frame(bytes((typ,))+b''.join(unary(i) for i in a)))
 return mark(s)
def check_resolution(F,r):
 try:
  cs=C.parsed(F)
  if cs is None or not Q.binary(r):return False
  payload=Q.unmark(r)
  if payload is None:return False
  fs=C.frames(payload)
  if not fs:return False
  lines=[]
  for f in fs:
   if not f:return False
   i=1;args=[]
   while i<len(f):
    a,i=readu(f,i);args.append(a)
   if f[0]==0:
    if len(args)!=1 or args[0]>=len(cs):return False
    line=set(cs[args[0]])
   else:
    if f[0]!=1 or len(args)!=3:return False
    p,q,x=args
    if p>=len(lines) or q>=len(lines):return False
    L,R=lines[p],lines[q]
    if (x,1) not in L or (x,0) not in R:return False
    line=(L-{(x,1)})|(R-{(x,0)})
   lines.append(line)
  return lines[-1]==set()
 except (ValueError,IndexError,TypeError):return False
# The actual old Q NO state is q+1, first-terminal after one step.
E=N.serialize([N.Row(2,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5);ep=N.parse(E,5);degree=Q.mark((1,))
assert ep is not None
banks=rawchecks=packets=packedbits=invalid=resolution=0
for m in (1,2,3,4):
 for R in product((0,1),repeat=m):
  A,rec=D['prefix'](R);w=D['extract'](A,rec,0)
  A=bytes(A);w=bytes(w)
  assert Q.val(A,w);banks+=1;rawchecks+=1
  raw=Q.unmark(A);M=N.Machine(raw,5,1,lambda s,a,w:ep[1][N.scan_index(s,a,w)])
  hist=[P.snap(M)];M.step();hist.append(P.snap(M));assert M.s==2
  z=bytes(Q.packet(P.build(E,raw,hist,1,())))
  # NO answer on a SAT bank entry: accepted only on invalid challenge.
  assert Q.qcheck(E,degree,A,b'',z,ep)
  assert not Q.qcheck(E,degree,A,w,z,ep)
  assert Q.fields(z)[1]==b'\x00'
  packets+=1;packedbits+=len(z)
  cs=tuple(C.parsed(A));assert len(cs)>0
  # Sound refutation of an actual UNSAT suffix-extension, NOT bank A.
  S=mark(N.encode_formula(cs+(((1,1),),((1,0),))))
  proof=receipt([(0,len(cs)),(0,len(cs)+1),(1,0,1,1)])
  assert check_resolution(S,proof);assert not check_resolution(A,proof)
  resolution+=1
  for bad in (receipt([(0,0)]),receipt([(1,0,1,1)]),
              receipt([(0,len(cs)),(0,len(cs)),(1,0,1,1)]),
              receipt([(0,len(cs)),(0,len(cs)+1),(1,0,1,0)]),b''):
   assert not check_resolution(S,bad);invalid+=1
  # Confirm the same genuine assignment to prior raw cannot satisfy
  # appended opposite units; exhaustive all actual marked payloads on
  # this diagnostic small family.
  m0=C.width(S)
  for a in product((0,1),repeat=m0):
   assert not Q.val(S,mark(a));rawchecks+=1
print('actual SAT bank entries',banks,'original literal raw checks',rawchecks,'passing false-NO packets only on invalid challenge',packets,'packed bits',packedbits)
print('actual sound resolution refutations of contradictory suffix extensions',resolution,'same proof rejected on actual SAT bank',resolution,'malformed/nonrefuting proof rejects',invalid)
