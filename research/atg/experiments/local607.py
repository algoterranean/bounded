#!/usr/bin/env python3
"""Extract exact clause-ID Macaulay unit consequences from range610 manifest.

No PV provenance upgrade: proves only literal Boolean consequence of supplied CNF.
"""
import argparse,json
from pathlib import Path
from functools import lru_cache
import macaulay599 as m

def propagate(cs):
    facts={};reasons={};order=[]
    while True:
        changed=False
        for cid,C in enumerate(cs,1):
            if any(facts.get(abs(l))==l for l in C):continue
            rest=[l for l in C if abs(l) not in facts]
            if not rest:raise ValueError("unit propagation has conflict")
            if len(rest)==1:
                l=rest[0];facts[abs(l)]=l;reasons[l]=cid;order.append(l);changed=True
        if not changed:return facts,reasons,order

def mul_poly(A,B):
    P=set()
    for x in A:
        for y in B:
            z=x|y
            if z in P:P.remove(z)
            else:P.add(z)
    return P

def falsity(l):
    b=1<<(abs(l)-1)
    return {0,b} if l>0 else {b}

def extract(C,reasons,targets,cap):
    visits=0
    @lru_cache(None)
    def witness(l):
        nonlocal visits
        cid=reasons[l];cl=C[cid-1]
        if l not in cl:raise AssertionError("resolution reason mismatch")
        # F_c + a_l Σ_j [prefix_j (1+a_j)]; prior derived -j
        # supplies (1+a_j) exactly.
        result={(cid,0)};prefix=falsity(l)
        for j in cl:
            if j==l:continue
            for q,S in witness(-j):
                for u in prefix:
                    visits+=1
                    if visits>cap:raise ValueError("flattened multiplication visit cap")
                    term=(q,S|u)
                    if term in result:result.remove(term)
                    else:result.add(term)
            prefix=mul_poly(prefix,falsity(j))
        return frozenset(result)
    return [witness(l) for l in targets],visits

def verify_terms(C,l,terms):
    P=set();k=0
    for cid,S in terms:
        clause=C[cid-1];k=max(k,len(set(m.pop(S))|m.support(clause)))
        for u in m.independent_terms(clause,S):
            if u in P:P.remove(u)
            else:P.add(u)
    if P!=falsity(l):raise ValueError("literal consequence identity failed")
    return k

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("mode",choices=["solve","verify"])
    p.add_argument("--manifest",required=True);p.add_argument("--dimacs",required=True)
    p.add_argument("--target",type=int,action="append");p.add_argument("--output");p.add_argument("--certificate")
    p.add_argument("--visit-cap",type=int,default=1000000)
    a=p.parse_args()
    n,C,b=m.stage(a.manifest,a.dimacs)
    if a.mode=="solve":
        if not a.target or not a.output:raise SystemExit("--target and --output required")
        facts,reason,order=propagate(C)
        if any(facts.get(abs(l))!=l for l in a.target):raise ValueError("target not derived by actual unit propagation")
        witnesses,visits=extract(C,reason,a.target,a.visit_cap)
        proofs=[]
        for l,terms in zip(a.target,witnesses):
            k=verify_terms(C,l,terms)
            proofs.append({"target_literal":l,"order":k,"terms":[{"clause_id":cid,"multiplier":m.encode_mask(S)} for cid,S in sorted(terms)]})
        out={"schema":"g607-literal-consequence-v1","binding":b,"unit_facts":len(order),"flattened_visits":visits,"proofs":proofs}
        Path(a.output).write_text(json.dumps(out,sort_keys=True,indent=2)+"\n")
        print(json.dumps({"unit_facts":len(order),"flattened_visits":visits,
                          "proofs":[{"target":r["target_literal"],"order":r["order"],"terms":len(r["terms"])} for r in proofs]}))
    else:
        d=json.loads(Path(a.certificate).read_text())
        if d["schema"]!="g607-literal-consequence-v1" or d["binding"]!=b:raise ValueError("binding mismatch")
        for row in d["proofs"]:
            l=row["target_literal"];terms=[]
            if not 1<=abs(l)<=n:raise ValueError("invalid literal")
            for z in row["terms"]:
                cid=z["clause_id"]
                if not 1<=cid<=len(C):raise ValueError("invalid clause ID")
                S=m.read_mask(z["multiplier"],n,row["order"]);terms.append((cid,S))
            k=verify_terms(C,l,terms)
            if k!=row["order"]:raise ValueError("order mismatch")
            print(json.dumps({"verified_target":l,"order":k,"terms":len(terms)}))
if __name__=="__main__":main()
