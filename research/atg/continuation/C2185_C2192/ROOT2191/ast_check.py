"""Interpret the exact literal Lean-exported Code tree, no primitive raw parser.
Interning and memoization only; all notation loops and cap semantics evaluated."""
import re,json,sys,hashlib
from pathlib import Path
from functools import lru_cache
sys.setrecursionlimit(30000)
raw=Path('/tmp/ROOT2191-valcode.txt').read_text()
ts=re.findall(r'\(|\)|[^\s()]+',raw)
nodes=[];intern={}
def node(x):
 if x not in intern:intern[x]=len(nodes);nodes.append(x)
 return intern[x]
def read(i):
 t=ts[i]
 if t!='(':return node((t,)),i+1
 k=ts[i+1];i+=2
 if k=='v':
  v=int(ts[i]);assert ts[i+1]==')';return node((k,v)),i+2
 cs=[]
 while ts[i]!=')':
  c,i=read(i);cs.append(c)
 return node((k,*cs)),i+1
root,i=read(0);assert i==len(ts)
def cap(x,y):return x if x<=y else 0
@lru_cache(maxsize=400000)
def ev(c,args):
 k,*cs=nodes[c]
 if k=='z':return 0
 if k=='s':return args[0]+1
 if k=='a':return args[0]+args[1]
 if k=='m':return args[0]*args[1]
 if k=='l':return args[0].bit_length()
 if k=='r':return args[0]>>args[1]
 if k=='h':return 1<<(args[0].bit_length()*args[1].bit_length())
 if k=='c':return et(cs[0],args)
 if k=='n':return rec(c,args[0],args[1:])
 raise AssertionError((k,args))
@lru_cache(maxsize=400000)
def et(t,args):
 k,*cs=nodes[t]
 if k=='v':return args[cs[0]]
 if k=='p':return ev(cs[0],tuple(et(j,args) for j in cs[1:]))
 raise AssertionError(k)
@lru_cache(maxsize=400000)
def rec(c,y,args):
 _,g,h0,h1,b=nodes[c]
 if y==0:return cap(ev(g,args),ev(b,(0,)+args))
 p=y>>1
 z=rec(c,p,args)
 return cap(ev(h1 if y&1 else h0,(z,p)+args),ev(b,(y,)+args))
cases=json.loads(Path(__file__).with_name('fixtures.json').read_text())
n=0
for f,w,expected in cases:
 v=ev(root,(f,w))
 assert v==int(expected),(f,w,v,expected)
 n+=1
 if n%100==0:print('checked',n,flush=True)
print('literal exported AST',len(raw),'chars',len(nodes),'interned nodes',hashlib.sha256(raw.encode()).hexdigest())
print('formed AST actual Q.val agreement',len(cases),'positive',sum(x[2] for x in cases),'negative',sum(not x[2] for x in cases))
