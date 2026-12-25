#!/usr/bin/env python3
"""R382 sparse branching and exact first-false failure certificate controls."""
from itertools import combinations
from random import Random
from pathlib import Path
import sys,copy
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import cnf,parse,V

def truth(lit,p,S):
    j=abs(lit)
    bit=(p[j-1]=='1') if j<=len(p) else (j in S)
    return bit==(lit>0)

def first_false(clauses,p,S):
    return next((c for c in clauses if not any(truth(l,p,S) for l in c)),None)

def free(c,p):
    return list(dict.fromkeys(l for l in c if l>len(p)))

def search(clauses,p,h,w,S=frozenset()):
    c=first_false(clauses,p,S)
    if c is None:return S,None
    opts=free(c,p)
    if len(S)>=h or not opts or len(opts)>w:
        return None,[]
    children=[]
    for j in opts:
        found,certificate=search(clauses,p,h,w,S|{j})
        if found is not None:return found,None
        children.append((j,certificate))
    return None,children

def check_certificate(clauses,p,h,w,tree):
    # Independent simultaneous scan of all guessed node assignments.
    flat=[]
    def collect(node,S):
        flat.append([S,node,False])
        if not isinstance(node,list):return False
        if len(S)>h or len(node)>w:return False
        labels=[j for j,_ in node]
        if len(set(labels))!=len(labels) or any(j<=len(p) or j in S for j in labels):return False
        return all(collect(ch,S|{j}) for j,ch in node)
    if not collect(tree,frozenset()):return False
    for c in clauses:
        for record in flat:
            S,node,done=record
            if done:continue
            good=False
            opts=[]
            for l in c:
                good |= truth(l,p,S)
                if l>len(p) and l not in opts:
                    opts.append(l)
            if good:continue
            expected=[] if len(S)==h or not opts or len(opts)>w else opts
            if expected != [j for j,_ in node]:return False
            record[2]=True
    return all(done for _,_,done in flat)

def structural(clauses,p,h,w):
    ones=p.count('1')
    for c in clauses:
        neg={-l for l in c if l<0}
        protected=(len(neg)>ones+h or any(j<=len(p) and p[j-1]=='0' for j in neg)
                   or any(0<j<=len(p) and p[j-1]=='1' for j in c))
        if not protected and len(free(c,p))>w:return False
    return True

def oracle(clauses,p,h):
    names=sorted({abs(l) for c in clauses for l in c if abs(l)>len(p)})
    for k in range(min(h,len(names))+1):
        for S in combinations(names,k):
            if all(any(truth(l,p,set(S)) for l in c) for c in clauses):
                return True
    return False

def main():
    rng=Random(382)
    exact=certs=tamper=overflow=0
    for _ in range(3000):
        names=rng.sample(range(1,100),rng.randrange(1,9))
        clauses=[[rng.choice((-1,1))*rng.choice(names) for _ in range(rng.randrange(0,8))]
                 for _ in range(rng.randrange(0,9))]
        F=cnf(clauses)
        clauses,m=parse(F)
        p=''.join(rng.choice('01') for _ in range(rng.randrange(min(m,4)+1)))
        h=rng.randrange(4);w=rng.randrange(1,4)
        S,tree=search(clauses,p,h,w)
        if S is not None:
            z=p+''.join('1' if j in S else '0' for j in range(len(p)+1,m+1))
            assert len(S)<=h and V(F,z)
            assert tree is None
        else:
            assert check_certificate(clauses,p,h,w,tree)
            certs+=1
            if tree:
                bad=copy.deepcopy(tree);bad.pop()
                assert not check_certificate(clauses,p,h,w,bad)
                tamper+=1
        if structural(clauses,p,h,w):
            assert (S is not None)==oracle(clauses,p,h)
            exact+=1
        elif S is None and oracle(clauses,p,h):
            overflow+=1
    F=cnf([[30,70,80]])
    clauses,m=parse(F)
    S,tree=search(clauses,'',1,2)
    assert S is None and oracle(clauses,'',1) and check_certificate(clauses,'',1,2,tree)
    # Arbitrarily many clauses with bounded free breadth and high names.
    F=cnf([[50,52]]+[[j,-50] for j in range(100,160)])
    clauses,m=parse(F)
    S,_=search(clauses,'',2,2)
    assert S is not None
    z=''.join('1' if j in S else '0' for j in range(1,m+1))
    assert V(F,z)
    print(f'R382: 3000 random cases; {exact} exact structural comparisons, {certs} failed-tree checks, {tamper} rejected missing-child certificates, {overflow} deliberate incomplete sparse-search cases.')

if __name__=='__main__':
    main()
