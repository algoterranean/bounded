"""G479 exact small-source quotient synthesis with real serialized native rows."""
import sys,itertools,collections
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,table,read_table,V
from complete406 import start,step,sym

def desc(h,c):
    s,x,j,k,A,B,_=c
    return (h,s,x,j,k,tuple(sorted((i,v) for i,v in A.items() if v)),
            tuple(sorted((i,v) for i,v in B.items() if v)))

def traces(e,Fs):
    q,rs=read_table(e);out=[]
    for F in Fs:
        c=start();rows=[]
        for h in range((len(F)+2)**2):
            if c[0]>=q:break
            s,x,j,k,A,B,oldout=c;sc=sym(F,x)
            d,a,b,di,dj,dk,em=rs[((s*4+sc)*3+A.get(j,0))*3+B.get(k,0)]
            new=step(q,rs,F,c)
            status='live' if d<q else 'yes' if d==q else 'no'
            rows.append((desc(h,c),sc,di,em,status,desc(h+1,new) if status=='live' else None,x,new[1],h))
            c=new
        out.append((F,rows))
    return out

def graph(tr):
    nodes={};edges=[]
    def idx(p):
        if p not in nodes:nodes[p]=len(nodes)
        return nodes[p]
    for F,rows in tr:
        for p,sc,di,em,st,w,x,y,h in rows:
            a=idx(p);b=idx(w) if w is not None else None
            edges.append((a,sc,(di,em,st),b))
    return nodes,sorted(set(edges),key=lambda e:(e[0],e[1],e[2],-1 if e[3] is None else e[3]))

def verify_partition(edges,part):
    seen={}
    for u,sc,act,w in edges:
        k=(part[u],sc);val=(act,None if w is None else part[w])
        if k in seen and seen[k]!=val:return False
        seen[k]=val
    return True

def trymerge(edges,part,a,b):
    p=list(part)
    def merge(x,y):
        for j,z in enumerate(p):
            if z==y:p[j]=x
    merge(a,b)
    while True:
        seen={};forced=None
        for u,sc,act,w in edges:
            k=(p[u],sc);v=None if w is None else p[w]
            if k in seen:
                old,ow=seen[k]
                if old!=act:return None
                if ow!=v:forced=(ow,v);break
            else:seen[k]=(act,v)
        if forced is None:assert verify_partition(edges,p);return p
        assert forced[0] is not None and forced[1] is not None
        merge(*forced)

def greedy(nodes,edges,C):
    part=list(range(len(nodes)));fail=0
    while len(set(part))>C:
        result=None
        for a,b in itertools.combinations(sorted(set(part)),2):
            result=trymerge(edges,part,a,b)
            if result is not None:break
            fail+=1
        if result is None:break
        part=result
    assert verify_partition(edges,part)
    return part,fail

# Functional propagation (strict move request).
def functional(edges,T,partial=False):
    assigned={0:0}
    while True:
        changed=False
        for u,sc,act,w in edges:
            if u not in assigned:continue
            key=(assigned[u],sc)
            if key not in T:return 'need',(key,act,None if w is None else assigned.get(w))
            val,d=T[key]
            if val!=act:return 'bad',('action',u,sc,key,val,act)
            if w is not None:
                if w in assigned and assigned[w]!=d:return 'bad',('class',w,assigned[w],d)
                if w not in assigned:assigned[w]=d;changed=True
        if not changed:return 'ok',assigned

def synth_functional(edges,C):
    visited=0
    def go(T):
        nonlocal visited;visited+=1
        status,item=functional(edges,T)
        if status=='ok':return dict(T)
        if status=='bad':return None
        key,act,forced=item
        choices=[None] if act[2]!='live' else ([forced] if forced is not None else range(C))
        for d in choices:
            T[key]=(act,d)
            found=go(T)
            if found is not None:return found
            del T[key]
        return None
    return go({}),visited

# Exact finite-source oracle: every report has a genuine original raw word and row.
def oracle(tr,T):
    for F,rows in tr:
        c=0
        for p,sc,di,em,status,w,x,y,h in rows:
            key=(c,sc)
            if key not in T:return 'need',(F,h,key,em,status,x,y)
            (tdi,tem,tstatus),d=T[key]
            ty=min(len(F)+1,max(0,x+tdi-1))
            if (ty,tem,tstatus)!=(y,em,status):return 'bad',(F,h,key,(y,em,status),(ty,tem,tstatus))
            if status=='live':c=d
    return 'ok',None

def choices(item,C):
    F,h,key,em,status,x,y=item
    moves=[di for di in range(3) if min(len(F)+1,max(0,x+di-1))==y]
    return [((di,em,status),d) for di in moves for d in (range(C) if status=='live' else [None])]

# Complete conflict-driven source synthesis, returning a negative tree if none.
def synth_source(tr,C):
    visited=0
    def go(T):
        nonlocal visited;visited+=1
        status,item=oracle(tr,T)
        if status=='ok':return dict(T),None
        if status=='bad':return None,('bad',item)
        key=item[2];sub=[]
        assert key not in T
        for val in choices(item,C):
            T[key]=val
            found,tree=go(T)
            if found is not None:return found,None
            sub.append((val,tree));del T[key]
        return None,('need',item,sub)
    T,tree=go({})
    return T,tree,visited

def verify_negative(tr,C,tree,T=None):
    if T is None:T={}
    status,item=oracle(tr,T)
    assert status==tree[0] and item==tree[1]
    if status=='bad':return 1
    assert status=='need'
    key=item[2];assert key not in T
    assert {v for v,_ in tree[2]}==set(choices(item,C))
    leaves=0
    for val,child in tree[2]:
        T[key]=val;leaves+=verify_negative(tr,C,child,T);del T[key]
    return leaves

Fs=[cnf([[1]]*2),cnf([[-1]]*2)]
# Genuine growing work contents irrelevant to visible output.
writer=table(1,lambda s,i,a,b:(1,1,b,1,2,1,2) if i==3 else (0,1,b,2,2,1,0))
tr=traces(writer,Fs);N,edges=graph(tr)
gp,gfail=greedy(N,edges,1);assert len(set(gp))==1
ft,fn=synth_functional(edges,1);assert ft is not None and functional(edges,ft)[0]=='ok'
st,_,sn=synth_source(tr,1);assert st is not None and oracle(tr,st)[0]=='ok'
# Actual observable parity toggle produces true one-class incompatibility.
toggle=table(2,lambda s,i,a,b:(3,a,b,1,1,1,0) if i==3 else
             (s,a,b,2,1,1,0) if i==0 else (1-s,a,b,2,1,1,s+1))
tr2=traces(toggle,Fs);N2,E2=graph(tr2)
f1,_=synth_functional(E2,1);assert f1 is None
f2,_=synth_functional(E2,2);assert f2 is not None
s1,tree,n1=synth_source(tr2,1);assert s1 is None and tree is not None
leaves=verify_negative(tr2,1,tree)
s2,_,n2=synth_source(tr2,2);assert s2 is not None and oracle(tr2,s2)[0]=='ok'
# Find genuine immediate incompatible row pair sharing raw scan symbol.
conflict=next((a,b) for a in E2 for b in E2 if a[1]==b[1] and a[2]!=b[2])
# Candidate remembers first sign, actual original forgets and emits the second.
cor=[cnf([[1],[2]]),cnf([[-1],[-2]])];n=len(cor[0]);q=n+2
old=table(q,lambda s,i,a,b:(q+1,a,b,1,1,1,0) if i==3 else
          (min(s+1,q-1),a,b,2,1,1,i if s==21 and i in (1,2) else 0))
tr3=traces(old,cor);N3,E3=graph(tr3)
def ci(t,bit):return 2*t+bit
candidate={}
for s in range(q):
    for bit in (0,1):
        for sc in range(4):
            if sc==3:candidate[ci(s,bit),sc]=((1,0,'no'),None);continue
            nextbit=sc-1 if s==6 and sc in (1,2) else bit
            em=bit+1 if s==21 and sc in (1,2) else 0
            candidate[ci(s,bit),sc]=((2,em,'live'),ci(min(s+1,q-1),nextbit))
assert oracle(tr3,candidate)[0]=='ok'
bad,item=functional(E3,candidate);assert bad=='bad' and item[0]=='class'
mixed=traces(old,cor+[cnf([[1],[-2]])])
assert oracle(mixed,candidate)[0]=='bad'
print(f"passed greedy actual writer quotient1 ({len(N)} descriptors), functional/source search {fn}/{sn} nodes; true toggle C=1 negative tree {n1} nodes/{leaves} actual BAD leaves, C=2 success {n2} nodes; correlated raw candidate source-equivalent but functional class conflict, actual mismatch on enlarged source")
def anticheck_words(tree):
    out={tree[1][0]}
    if tree[0]=='need':
        for _,child in tree[2]:out|=anticheck_words(child)
    return out
anti=anticheck_words(tree)
anti_tr=[(F,rs) for F,rs in tr2 if F in anti]
assert len(anti_tr)==len(anti)
# Exhaust literal 1-state tables (27 options per actual scan symbol), independently
# checking mismatch on the small real source-word antichecker extracted from tree.
opts=[((di,em,st),0 if st=='live' else None)
      for di,em,st in itertools.product(range(3),range(3),('live','yes','no'))]
count=0
for entries in itertools.product(opts,repeat=4):
    T={(0,i):entries[i] for i in range(4)}
    assert oracle(anti_tr,T)[0]=='bad'
    count+=1
print(f"checked extracted {len(anti)}-word genuine finite antichecker against all {count} literal one-state transducer tables")
# Actual greedy non-minimality, not merely an abstract partition counterexample.
ds=[[1,0,0,0],[0,0,0,0]];em=[[2,0,2,0],[2,2,0,1]]
nonmin=table(2,lambda s,i,a,b:(3,a,b,1,1,1,em[s][i]) if i==3 else
             (ds[s][i],a,b,2,1,1,em[s][i]))
Fs4=[cnf([[a],[2*b]]) for a,b in itertools.product((-1,1),repeat=2)]
tr4=traces(nonmin,Fs4);N4,E4=graph(tr4)
p4,fail4=greedy(N4,E4,1);f4,n4=synth_functional(E4,2)
assert len(set(p4))>2 and f4 is not None
print(f"actual greedy non-minimality: {len(N4)} genuine descriptors, locally maximal {len(set(p4))} classes ({fail4} failed merge trials), complete functional search finds 2 classes in {n4} nodes")
