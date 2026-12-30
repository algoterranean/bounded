import sys
from pathlib import Path
from itertools import product
from random import Random
from math import prod
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
sys.dont_write_bytecode=True
from native_wrapper1130 import Row, Machine, serialize, parse, scan_index

def raw(f):
    z=[]
    for c in f:
        z.extend((0,0,0))
        for j,p in c:z.extend((0,1,0 if p else 1)+(1,0,0)*(j+1)+(1,0,1))
        z.extend((0,0,1))
    return tuple(z+[1])
def parse_raw(z):
    i=0;f=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;c=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;c.append((j-1,p))
        i+=3;f.append(c)
    return f
def val(f,a):return all(any(a[j]==p for j,p in c) for c in f)
def vars_of(f):return sorted({j for c in f for j,p in c})
def bags(f):
    vs=vars_of(f)
    hits={j:[i for i,c in enumerate(f) if any(a==j for a,p in c)] for j in vs}
    return [[j for j in vs if hits[j][0]<=i<=hits[j][-1]] for i in range(len(f))]
def count(f,p=None,prefix={}):
    states={():1};prev=[]
    for clause,bag in zip(f,bags(f)):
        nxt={}
        for x in product((False,True),repeat=len(bag)):
            a=dict(zip(bag,x))
            if any(j in prefix and a[j]!=prefix[j] for j in bag):continue
            if not any(a[j]==s for j,s in clause):continue
            n=sum(c for y,c in states.items() if all(a[j]==b for j,b in zip(prev,y) if j in a))
            nxt[x]=n if p is None else n%p
        states=nxt;prev=bag
    n=sum(states.values())
    return n if p is None else n%p
def primes(k):
    ps=[];p=2
    while len(ps)<k:
        if all(p%q for q in ps if q*q<=p):ps.append(p)
        p+=1
    return ps
def witness(f):
    vs=vars_of(f);ps=primes(len(vs)+1)
    p=next((p for p in ps if count(f,p)),None)
    if p is None:return None
    a={}
    for j in vs:
        a[j]=0
        if not count(f,p,a):a[j]=1
        assert count(f,p,a)
    out=tuple(a.get(j,0) for j in range(max(vs,default=-1)+1))
    assert val(f,out)
    return out
R=Random(1465);controls=[0,0,0,0]
for n in range(1,7):
    for _ in range(80):
        f=[[(R.randrange(n),R.randrange(2)) for k in range(R.randrange(4))] for i in range(R.randrange(8))]
        assert parse_raw(raw(f))==f
        vs=vars_of(f)
        brute=sum(val(f,dict(zip(vs,x))) for x in product((0,1),repeat=len(vs)))
        assert count(f)==brute
        controls[0]+=1
        for p in primes(len(vs)+1):
            assert count(f,p)==brute%p
            controls[1]+=1
        assert (witness(f) is not None)==bool(brute)
        controls[2]+=1
for n in (5,10,20,40,80):
    f=[[(i,True),(i+1,False)] for i in range(n-1)]
    assert max(map(len,bags(f)))==2
    assert count(f)==n+1
    assert witness(f) is not None
    controls[3]+=1
# Actual serialized finite lookup fixture for small raw keys.
fixtures=[[],[[]],[[(0,True)]],[[(0,False)],[(0,True)]]]
words=[raw(f) for f in fixtures]
trie=[{}];ends={}
for w,f in zip(words,fixtures):
    j=0
    for bit in w:
        if bit not in trie[j]:trie[j][bit]=len(trie);trie.append({})
        j=trie[j][bit]
    ends[j]=bool(count(f))
# state0 is special start; all trie nodes shifted one
q=len(trie)+1
def rule(s,a,w):
    if s==0:return Row(1,tuple(w)+(2,1,1,1,1,1))
    j=s-1
    if a==3:return Row(q if ends.get(j,False) else q+1,tuple(w)+(1,)*6)
    if a in (1,2) and a-1 in trie[j]:
        return Row(trie[j][a-1]+1,tuple(w)+(2,1,1,1,1,1))
    return Row(q+1,tuple(w)+(1,)*6)
rows=tuple(rule(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
e=serialize(rows,q,5);assert parse(e,5)==(q,rows)
memo={};physical=0
def reply(F,chall):
    global physical
    key=(F,chall)
    if key in memo:return memo[key]
    f=parse_raw(F)
    M=Machine(F,5,q,lambda i,a,w:rows[scan_index(i,a,w)])
    hist=[]
    while M.s<q:
        hist.append((M.s,M.h,tuple(M.head)))
        M.step()
    hist.append((M.s,M.h,tuple(M.head)))
    assert M.t<=(len(F)+2)**2 and len(hist)==M.t+1
    ans=M.s==q
    assert ans==bool(count(f))
    w=witness(f) if ans else None
    assert (ans and w is not None and val(f,w)) or (not ans and not count(f))
    memo[key]=(tuple(hist),w)
    physical+=1
    return memo[key]
r0=reply(words[0],())
key=words[2] if len(r0[0])%2 else words[1]
r1=reply(key,())
assert reply(key,())==r1
r2=reply(words[3],())
assert r2[1] is None
print('raw exact counts, prime residues, witness searches, connected paths:',*controls)
print('actual native fixture distinct replies, serialized rows, repeated consistency:',physical,len(rows),1)
