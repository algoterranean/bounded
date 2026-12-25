#!/usr/bin/env python3
"""E766 incidence graph separator support DP on actual raw native CNF; finite control."""
from pathlib import Path
from itertools import combinations,product
import random,sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'baseline'/'Track_A'))
from checks import cnf,parse,V

def solve(raw):
    try:cs,mx=parse(raw)
    except ValueError:return None,0,0
    if any(not c for c in cs):return None,0,0
    cs=[tuple(sorted(set(c))) for c in cs if not set(c)&{-v for v in c}]
    vs={(0,abs(v)) for c in cs for v in c}|{(1,j) for j in range(len(cs))}
    adj={x:set() for x in vs}
    for j,c in enumerate(cs):
        for l in c:
            u,v=(0,abs(l)),(1,j);adj[u].add(v);adj[v].add(u)
    def comps(vs):
        left=set(vs);out=[]
        while left:
            x=min(left);q=[x];left.remove(x);cc={x}
            for x in q:
                nxt=left&adj[x];left-=nxt;cc|=nxt;q.extend(sorted(nxt))
            out.append(cc)
        return out
    def build(vs,b,anc=()):
        if not vs:return (anc,[])
        for j in range(min(len(vs),b+1)+1):
            for sep in combinations(sorted(vs),j):
                cc=comps(vs-set(sep))
                if any(len(c)*2>len(vs) for c in cc):continue
                bag=anc+sep;kids=[]
                for c in cc:
                    h=build(c,b,bag)
                    if h is None:return None
                    kids.append(h)
                return bag,kids
        return None
    for b in range(len(vs)+1):
        tree=build(vs,b)
        if tree is not None:break
    assert tree is not None
    bags=[];children=[]
    def visit(node):
        i=len(bags);bags.append(node[0]);children.append([])
        for c in node[1]:children[i].append(visit(c))
        return i
    visit(tree)
    local=[[] for _ in bags]
    for c,C in enumerate(cs):
        for l in C:
            j=next(i for i,bag in enumerate(bags) if (0,abs(l)) in bag and (1,c) in bag)
            local[j].append((abs(l),c,l>0))
    varlist=[tuple(v for t,v in bag if t==0) for bag in bags]
    clalist=[tuple(v for t,v in bag if t==1) for bag in bags]
    tbl=[None]*len(bags);work=0
    for i in reversed(range(len(bags))):
        vv,cc=varlist[i],clalist[i];cv={c:j for j,c in enumerate(cc)}
        # map parent assignment -> projected parent clause flags -> child witness state
        support=[]
        for j in children[i]:
            assert varlist[j][:len(vv)]==vv and clalist[j][:len(cc)]==cc
            m={}
            for a,fl in tbl[j]:
                if fl>>len(cc)!=(1<<(len(clalist[j])-len(cc)))-1:continue
                pa=a[:len(vv)];pf=fl&((1<<len(cc))-1)
                m.setdefault(pa,{}).setdefault(pf,(a,fl))
            support.append(m)
        states={}
        for a in product((0,1),repeat=len(vv)):
            val=dict(zip(vv,a))
            mask=0
            for v,c,sign in local[i]:
                if bool(val[v])==sign:mask|=1<<cv[c]
            acc={mask:[]}
            for m in support:
                nxt={}
                for fl,keys in acc.items():
                    for child_fl,key in m.get(a,{}).items():
                        nxt.setdefault(fl|child_fl,keys+[key]);work+=1
                acc=nxt
            for fl,keys in acc.items():states[(a,fl)]=keys;work+=1
        tbl[i]=states
    roots=[key for key in tbl[0] if key[1]==(1<<len(clalist[0]))-1]
    if not roots:return None,b,work
    vals={}
    def extract(i,key):
        a,fl=key
        for v,bit in zip(varlist[i],a):assert vals.setdefault(v,bit)==bit
        for j,key_j in zip(children[i],tbl[i][key]):extract(j,key_j)
    extract(0,roots[0])
    ans=''.join(str(vals.get(v,0)) for v in range(1,mx+1));assert V(raw,ans)
    return ans,b,work

def brute(raw):
    try:_,mx=parse(raw)
    except ValueError:return None
    for a in product('01',repeat=mx):
        a=''.join(a)
        if V(raw,a):return a
    return None

def main():
    rng=random.Random(1766); tests=['','110','000010101001','0','10',cnf([[]]),cnf([[2,-2]]),cnf([[7],[-7]])]
    for _ in range(280):
        r=rng.randrange(1,8)
        tests.append(cnf([[rng.choice((-1,1))*rng.randint(1,r) for _ in range(rng.randrange(0,5))] for _ in range(rng.randrange(0,9))]))
    yes=total=0
    for raw in tests:
        a,b,w=solve(raw);assert (a is None)==(brute(raw) is None)
        if a is not None:assert V(raw,a);yes+=1
        total+=w
    controls=[]
    for r in (24,48,96):
        # Single long clause and collection of contradictory unit clauses
        # provide low-width incidence despite the first's large primal clique.
        for name,cs,expect in [('long', [list(range(1,r+1))],True),('long-NO',[list(range(1,r+1))]+[[-v] for v in range(1,r+1)],False)]:
            a,b,w=solve(cnf(cs));assert (a is not None)==expect and b<=1
            controls.append((name,r,b,w))
    print(f'E766 incidence: {len(tests)} native tests, {yes} YES, {total} table transitions; large clauses {controls} PASS')
if __name__=='__main__':main()
