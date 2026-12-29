"""Evaluate actual Lean-emitted intrinsic Code ASTs with hash-consing.
Notation performs precisely historical recValue's capped prefix recursion.
This is cross-executor finite control, not Lean kernel execution of receipts."""
from pathlib import Path
import re,functools
nodes=[];intern={}
def make(x):
 x=tuple(x)
 if x not in intern:intern[x]=len(nodes);nodes.append(x)
 return intern[x]
def parse(s):
 t=iter(re.findall(r'\(|\)|[^\s()]+',s));tok=next(t,None)
 def one():
  nonlocal tok
  a=tok;tok=next(t,None)
  if a!='(':return make((a,))
  tag=tok;tok=next(t,None)
  if tag=='v':
   x=int(tok);tok=next(t,None);assert tok==')';tok=next(t,None);return make(('v',x))
  z=[tag]
  while tok!=')':z.append(one())
  tok=next(t,None)
  return make(z)
 n=one();assert tok is None;return n
@functools.lru_cache(maxsize=300000)
def ev(c,x):
 z=nodes[c];a=z[0]
 if a=='z':return 0
 if a=='s':return x[0]+1
 if a=='a':return x[0]+x[1]
 if a=='m':return x[0]*x[1]
 if a=='l':return x[0].bit_length()
 if a=='r':return x[0]>>x[1]
 if a=='h':return 1<<(x[0].bit_length()*x[1].bit_length())
 if a=='v':return x[z[1]]
 if a=='p':return ev(z[1],tuple(ev(u,x) for u in z[2:]))
 if a=='c':return ev(z[1],x)
 if a=='n':
  g,h0,h1,b=z[1:];y,*rest=x;rest=tuple(rest);prev=0
  v=ev(g,rest);v=v if v<=ev(b,(0,)+rest) else 0
  for bit in bin(y)[2:] if y else '':
   cur=2*prev+int(bit);v=ev(h1 if bit=='1' else h0,(v,prev)+rest)
   if v>ev(b,(cur,)+rest):v=0
   prev=cur
  return v
 raise AssertionError(z)
codes=[parse(s) for s in Path('/tmp/G2036-codes.txt').read_text().splitlines()]
n=0
for l in Path(__file__).with_name('Checks.lean').read_text().splitlines():
 m=re.fullmatch(r'\((\d+),#\[([^]]*)\],(\d+)\),?',l)
 if not m:continue
 tag=int(m[1]);args=tuple(map(int,m[2].split(',')));expected=int(m[3])
 got=ev(codes[tag],args)
 assert got==expected,(n,tag,got,expected)
 n+=1
print('actual exported intrinsic code evaluator:',n,'finite checks PASS;',len(nodes),'hash-consed nodes')
