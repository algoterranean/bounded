"""Semantic alias composed KPT replay on the actual R3081 two-layer native router.
A fixed shared literal scanner scaffold compresses long deterministic stretches;
the two differing raw-bit depths are genuine dynamically allocated pools."""
from pathlib import Path
from itertools import product
import sys
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N
F0=N.encode_formula([[(0,True)],[(0,True)]])
F1=N.encode_formula([[(0,False)],[(0,False)]])
j0,j1=[i for i,(a,b) in enumerate(zip(F0,F1)) if a!=b]
prefix=F0[:j0]; mid=F0[j0+1:j1]; suffix=F0[j1+1:]
assert prefix==F1[:j0] and mid==F1[j0+1:j1] and suffix==F1[j1+1:]
HEADER=N.encode_formula([[(0,True),(0,False)]])
def canon(F):
    F=tuple(F)
    while F[:len(HEADER)]==HEADER:
        F=F[len(HEADER):]
    return F
for F,w in ((F0,(1,)),(F1,(0,))):
    assert canon(HEADER+F)==F and N.raw_verify(F,w)==N.raw_verify(HEADER+F,w)
B=2; h=4; nxt=1
def new():
 global nxt
 s=nxt;nxt+=1;return s
def scan_chain(seq):
 return [new() for _ in range(len(seq)+1)]
pre=scan_chain(prefix); middle=[scan_chain(mid) for _ in range(B)]; endscan=[scan_chain(suffix) for _ in range(B)]
groups={}
def switch_chain(key,count):
 s=new();start=s;g=[]
 for j in range(count):
  if nxt%2:new()
  u,v=new(),new();g.append((s,u,v));s=u
 groups[key]=g
 return start
route={}
for l,parents in ((0,[0]),(1,range(B))):
 for x,b in product(parents,(0,1)):
  route[l,x,b]=switch_chain(('r',l,x,b),B*h)
ends=[switch_chain(('e',j),h) for j in range(B)]
hdr=[new() for _ in HEADER]
back=[None]+[new() for _ in HEADER]
q=nxt+1
stay=(0,)*5+(1,)*6;move=(0,)*5+(2,)+(1,)*5;zero=(0,)*5
rows=[N.Row(q+1,stay)]*(q*N.SCAN_D)
def put(s,a,d,act):
 rows[N.scan_index(s,a,zero)]=N.Row(d,act)
def scan(seq,nodes):
 for i,b in enumerate(seq):put(nodes[i],b+1,nodes[i+1],move)
put(0,0,hdr[0],move)
left=(0,)*5+(0,)+(1,)*5
for i,s in enumerate(hdr):
    for a in (1,2,3):
        match=(a==HEADER[i]+1)
        if match:
            put(s,a,hdr[(i+1)%len(HEADER)],move)
        elif i==0:
            put(s,a,pre[0],stay)
        else:
            put(s,a,back[i],stay)
for i in range(1,len(back)):
    for a in range(4):
        put(back[i],a,pre[0] if i==1 else back[i-1],left)
scan(prefix,pre)
for ns in middle:scan(mid,ns)
for ns in endscan:scan(suffix,ns)
for (l,x,b),start in route.items():
 parent=pre[-1] if l==0 else middle[x][-1]
 put(parent,b+1,start,stay)
 for i,(s,u,v) in enumerate(groups[('r',l,x,b)]):
  target=i//h
  dest=middle[target][0] if l==0 else endscan[target][0]
  put(s,b+1,u,stay)
  put(v,b+1,dest,move)
for j in range(B):
 put(endscan[j][-1],3,ends[j],stay)
 for s,u,v in groups[('e',j)]:
  put(s,3,u,stay);put(v,3,q,stay)
def symbol(key):
 return 3 if key[0]=='e' else key[-1]+1
pos={g:tuple(q+1+N.scan_index(s,symbol(g),zero)*(N.width(q)+22)+N.width(q)-1 for s,u,v in rows0)
     for g,rows0 in groups.items()}
E=bytearray(N.serialize(rows,q,5))
assert all(not E[i] for ps in pos.values() for i in ps)
def blockbits(g,j):return tuple(E[i] for i in pos[g][j*h:(j+1)*h])
def obs():
 blocks=[blockbits(g,j) for g in groups for j in range(len(pos[g])//h)]
 # A linear parity and one global quadratic observation. Restricting to
 # one block leaves one quadratic product and output rank ≤2.
 return (sum(map(sum,blocks))%2,(sum(b[0]*b[1] for b in blocks)+
         blockbits(('r',0,0,0),0)[0]*blockbits(('r',1,0,1),1)[0])%2)
obs0=obs()
used=[set(),set()]
fibers=[];deltas=[];activated=[]
def activate(g,j):
 # All-zero relevant router chain; only preselected target block may vary.
 assert not any(E[i] for i in pos[g])
 valid=[]
 for b in product((0,1),repeat=h):
  for i,x in enumerate(b):E[pos[g][j*h+i]]=x
  if obs()==obs0:valid.append(b)
  for i in range(h):E[pos[g][j*h+i]]=0
 assert len(valid)%2==0 and len(valid)>1
 b=next(b for b in valid if any(b))
 for i,x in enumerate(b):
  if x:
   E[pos[g][j*h+i]]=1
   s,u,v=groups[g][j*h+i];put(s,symbol(g),v,stay)
 fibers.append(len(valid));deltas.append(b);activated.append((g,j))
 assert obs()==obs0
 assert blockbits(g,j)==b
 assert all(not E[i] for k,i in enumerate(pos[g]) if k//h!=j)
def alloc(l,parent,b,j):
 assert j not in used[l];activate(('r',l,parent,b),j)
 used[l].add(j)
def real_run(F,submitted,w):
 M=N.Machine(F,5,q,lambda s,a,v:rows[N.scan_index(s,a,v)])
 H=[Q.snap(M)]
 while M.s<q:
  M.step();H.append(Q.snap(M));assert M.t<=q+4*len(F)+4
 sign=M.s==q
 rec=Q.build(E,F,H,12,w if sign else None)
 ok=Q.check_q(E,Q.mark(F),Q.mark([1]*12),Q.mark(submitted),rec,(q,rows))
 assert ok==(sign or not N.raw_verify(F,submitted))
 return sign,ok,rec


def route0():return bool(any(blockbits(('r',0,0,0),1)))
def route1():return bool(any(blockbits(('r',0,0,1),0)))
def yes0():return bool(any(blockbits(('e',0),0)))
def yes1():return bool(any(blockbits(('e',1),0)))
def W1():
    F=HEADER+F0 if route1() else F0
    w=E[:] if yes0() and yes1() else ((1,) if route1() else ())
    return F,w
def W2(z):
    F=F1 if ((z.n==len(HEADER)+len(F0))==route1()) else F0
    F=HEADER+F if yes0() else F
    w=E[:] if yes0() and yes1() else ((0,) if canon(F)==F1 else (1,))
    return F,w
def ensure(K):
    if K==F0 and not route0():
        alloc(0,0,0,1);alloc(1,1,0,0)
    if K==F1 and not route1():
        alloc(0,0,1,0);alloc(1,0,1,1)
def stored(F):return (1,) if canon(F)==F0 else (0,)
def candidate(F,w):
    global checks
    checks+=1
    assert N.raw_verify(F,stored(F))
    return real_run(F,w,stored(F))
checks=0;signs=[];oks=[];changed=False;frozenwrong=False
for it in range(3):
    fa,wa=W1();ensure(canon(fa))
    fa,wa=W1();s,oka,za=candidate(fa,wa)
    fb,wb=W2(za);ensure(canon(fb))
    fc,wc=W1()
    assert canon(fc)==canon(fa)==F0
    sc,okc,zc=candidate(fc,wc)
    assert sc==s
    fd,wd=W2(zc);assert canon(fd)==canon(fb)==F1
    sd,okd,zd=candidate(fd,wd)
    if fa!=fc:
        assert za!=zc and za.n!=zc.n and oka and not okc
        assert canon(W2(za)[0])==F0 and canon(W2(za)[0])!=canon(fd)
        changed=True;frozenwrong=True
    signs.append((int(sc),int(sd)));oks.append((okc,okd))
    if okc and okd:break
    F,s,w=(fc,sc,wc) if not okc else (fd,sd,wd)
    assert not s and N.raw_verify(F,w) and tuple(w)==stored(F)
    activate(('e',0 if canon(F)==F0 else 1),0)
assert signs==[(0,0),(1,0),(1,1)]
assert oks==[(False,False),(True,False),(True,True)]
assert changed and frozenwrong
assert E==bytearray(N.serialize(rows,q,5)) and N.parse(E,5)==(q,tuple(rows))
print('actual alias native states',q,'header bits',len(HEADER),
      'lex candidate signs',signs,'Q-validity',oks,
      'prior raw alias and physical packet change',changed,
      'frozen-old-packet canonical query wrong',frozenwrong,
      'native Q checks',checks,'allocation fibers',fibers)
