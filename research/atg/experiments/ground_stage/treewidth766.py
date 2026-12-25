#!/usr/bin/env python3
"""E766 exact raw native CNF separator DP finite controls (no native table or formal proof)."""
from pathlib import Path
from itertools import combinations, product
import random, sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'baseline'/'Track_A'))
from checks import cnf,parse,V

def solve(raw):
    try: clauses,mx=parse(raw)
    except ValueError:return None,0,0
    if any(not c for c in clauses):return None,0,0
    cs=[tuple(sorted(set(c))) for c in clauses if not set(c)&{-v for v in c}]
    verts=set(abs(v) for c in cs for v in c)
    adj={v:set() for v in verts}
    for c in cs:
        for a,b in combinations(sorted(set(map(abs,c))),2):
            adj[a].add(b);adj[b].add(a)
    def comps(vs):
        left=set(vs); out=[]
        while left:
            seed=min(left); q=[seed];left.remove(seed);cc={seed}
            for v in q:
                nxt=adj[v]&left
                left-=nxt;cc|=nxt;q.extend(sorted(nxt))
            out.append(cc)
        return out
    def hierarchy(vs,b,anc=()):
        if not vs: return (anc,[])
        for s in range(min(b+1,len(vs))+1):
            for sep in combinations(sorted(vs),s):
                cc=comps(vs-set(sep))
                if any(2*len(c)>len(vs) for c in cc):continue
                bag=anc+sep
                kids=[]
                for c in cc:
                    h=hierarchy(c,b,bag)
                    if h is None:break
                    kids.append(h)
                else:return (bag,kids)
                # any choice which separates is valid if b >= treewidth;
                # smaller b is not required to find all possible hierarchies.
                return None
        return None
    root=None
    for b in range(len(verts)+1):
        root=hierarchy(verts,b)
        if root is not None: break
    assert root is not None
    bags=[];children=[]
    def visit(node):
        bag,kids=node
        i=len(bags);bags.append(bag);children.append([])
        for kid in kids:children[i].append(visit(kid))
        return i
    visit(root)
    local=[[] for _ in bags]
    for c in cs:
        valid=[i for i,bag in enumerate(bags) if set(map(abs,c))<=set(bag)]
        assert valid
        local[min(valid)].append(c)
    tbl=[None]*len(bags)
    count=0
    for i in reversed(range(len(bags))):
        bag=bags[i];idx={v:j for j,v in enumerate(bag)}
        # child bags retain the whole parent bag, always as an initial tuple
        # (the ancestor sequence).
        supports=[]
        for j in children[i]:
            assert bags[j][:len(bag)]==bag
            p={}
            for a in tbl[j]:p.setdefault(a[:len(bag)],a)
            supports.append(p)
        valid={}
        for a in product((0,1),repeat=len(bag)):
            count+=1
            if not all(any(bool(a[idx[abs(v)]])==(v>0) for v in c) for c in local[i]):continue
            if not all(a in p for p in supports):continue
            valid[a]=[p[a] for p in supports]
        tbl[i]=valid
    if not tbl[0]:return None,b,count
    assignment={}
    def extract(i,a):
        for v,bit in zip(bags[i],a):
            assert assignment.setdefault(v,bit)==bit
        for j,a_j in zip(children[i],tbl[i][a]):extract(j,a_j)
    extract(0,next(iter(tbl[0])))
    ans=''.join(str(assignment.get(v,0)) for v in range(1,mx+1))
    assert V(raw,ans)
    return ans,b,count

def brute(raw):
    try:_,mx=parse(raw)
    except ValueError:return None
    for a in product('01',repeat=mx):
        a=''.join(a)
        if V(raw,a):return a
    return None

def main():
    rng=random.Random(766); checks=0;positive=0; states=0
    cases=['','110','000010101001','0','10',cnf([[]]),cnf([[2,-2]]),cnf([[7],[-7]])]
    for _ in range(360):
        r=rng.randrange(1,9)
        cases.append(cnf([[rng.choice((-1,1))*rng.randint(1,r) for _ in range(rng.randrange(0,5))] for _ in range(rng.randrange(0,10))]))
    for raw in cases:
        a,b,s=solve(raw);ref=brute(raw)
        assert (a is None)==(ref is None)
        if a is not None:assert V(raw,a);positive+=1
        checks+=1;states+=s
    controls=[]
    for r in (24,48,96):
        for name,cs in [('path',[[i,-(i+1)] for i in range(1,r)]+[[r]]),('star',[[1,i] for i in range(2,r+1)]+[[-1]])]:
            raw=cnf(cs);a,b,s=solve(raw);assert a is not None and V(raw,a) and b<=1
            controls.append((name,r,b,s))
        raw=cnf([[1]]+[[ -i,i+1 ] for i in range(1,r)]+[[-r]])
        a,b,s=solve(raw);assert a is None and b<=1
        controls.append(('path-NO',r,b,s))
    print(f'E766: {checks} native raw controls, {positive} YES, {states} explored bag assignments; low-width controls {controls} PASS')
if __name__=='__main__':main()
