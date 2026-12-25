#!/usr/bin/env python3
"""G599 fixed-order Boolean Macaulay certificates for E597 stage manifests.

The checker verifies only the explicit Boolean instance and certificate. It
does not authenticate PV provenance or assert that the stage is complete.
"""
import argparse
from hashlib import sha256
from itertools import combinations
from math import comb
from pathlib import Path
import json
import time

SCHEMA="g599-macaulay-certificate-v1"

def digest(path):
    return sha256(Path(path).read_bytes()).hexdigest()

def dimacs(path):
    n=m=None;clauses=[];pending=[]
    for line in Path(path).read_text().splitlines():
        words=line.split()
        if not words or words[0]=="c":continue
        if words[0]=="p":
            if n is not None or len(words)!=4 or words[1]!="cnf":raise ValueError("bad DIMACS header")
            n,m=map(int,words[2:])
            if min(n,m)<0:raise ValueError("negative DIMACS count")
            continue
        if n is None:raise ValueError("DIMACS missing header")
        for word in words:
            lit=int(word)
            if lit==0:clauses.append(pending);pending=[]
            else:
                if abs(lit)>n:raise ValueError("literal outside DIMACS domain")
                pending.append(lit)
    if n is None or pending or len(clauses)!=m:raise ValueError("DIMACS clause count/terminator mismatch")
    return n,clauses

def stage(manifest,cnf):
    data=json.loads(Path(manifest).read_text())
    if data.get("schema")!="pv-ground-cnf-v1":raise ValueError("unexpected manifest schema")
    n,clauses=dimacs(cnf)
    variables=data["variables"];rows=data["clauses"]
    if [v["id"] for v in variables]!=list(range(1,n+1)):raise ValueError("manifest variable IDs mismatch")
    if any(not isinstance(v.get("key"),(list,dict,str,int)) or not v.get("kind") for v in variables):
        raise ValueError("manifest variable kind/key missing")
    if len(rows)!=len(clauses):raise ValueError("manifest clause count mismatch")
    for i,(row,lits) in enumerate(zip(rows,clauses),1):
        if row["id"]!=i or row["lits"]!=lits or not isinstance(row.get("provenance"),dict) or not row["provenance"].get("kind"):
            raise ValueError(f"clause {i}: provenance/manifest/DIMACS mismatch")
    return n,clauses,{"manifest_sha256_raw":digest(manifest),"dimacs_sha256_raw":digest(cnf),
                      "supplied_input_manifest_sha256":data.get("manifest_sha256")}

def masks(n,k):
    for j in range(min(n,k)+1):
        for S in combinations(range(n),j):yield sum(1<<i for i in S)

def support(lits):
    return frozenset(abs(x)-1 for x in lits)

def taut(lits):
    return any(-x in lits for x in lits)

def extsets(n,s,k):
    # All free multipliers disjoint from the clause support. Internal ones
    # either kill the column (positive literal) or repeat it (negative).
    out=[i for i in range(n) if i not in s]
    for j in range(min(k-len(s),len(out))+1):
        for e in combinations(out,j):yield sum(1<<i for i in e)

def pop(v):
    while v:
        bit=v&-v;yield bit.bit_length()-1;v^=bit

def checked_cost(n,clauses,k,lim):
    P=sum(comb(n,j) for j in range(min(n,k)+1))
    total=raw=dead=0;max_expansion=1
    for lits in clauses:
        r=len(support(lits))
        if r>k:dead+=1;continue
        ext=sum(comb(n-r,j) for j in range(min(n-r,k-r)+1))
        raw+=(1<<r)*ext
        if taut(lits):continue
        total+=ext;max_expansion=max(max_expansion,1<<r)
    rank_cap=min(P,total)
    # Full ambient estimate; producer uses explicitly discovered active rows.
    packed_bits=rank_cap*(P+total)
    limits={"max_basis":lim.max_basis,"max_columns":lim.max_columns,
            "max_packed_bits":lim.max_packed_bits,"max_expansion":lim.max_expansion,
            "max_term_visits":lim.max_term_visits}
    stats={"n":n,"clauses":len(clauses),"k":k,"basis_monomials":P,
           "all_literal_multiplier_columns":raw,"generated_columns":total,
           "out_of_order_clauses":dead,"full_ambient_packed_basis_bits_bound":packed_bits,
           "max_column_expansion_terms":max_expansion,"limits":limits}
    if total>lim.max_columns or max_expansion>lim.max_expansion or total*max_expansion>lim.max_term_visits:
        raise ValueError("column/expansion precharge limit exceeded: "+json.dumps(stats,sort_keys=True))
    return stats

def polynomial(lits):
    # Producer: multiply literal-falsity factors in Boolean quotient.
    p={0}
    for lit in sorted(set(lits)):
        bit=1<<(abs(lit)-1)
        factor=(bit,) if lit<0 else (0,bit)
        new=set()
        for a in p:
            for b in factor:
                v=a|b
                if v in new:new.remove(v)
                else:new.add(v)
        p=new
    return p

def encode_mask(v):
    return [i+1 for i in pop(v)]

def read_mask(a,n,k):
    if not isinstance(a,list) or any(type(i)!=int or i<1 or i>n for i in a) or a!=sorted(set(a)) or len(a)>k:
        raise ValueError("invalid squarefree monomial")
    return sum(1<<(i-1) for i in a)

def solve(a):
    n,clauses,binding=stage(a.manifest,a.dimacs)
    stats=checked_cost(n,clauses,a.k,a)
    t=time.monotonic()
    # Discover the exact monomials that can occur in any generated column.
    # Other ambient rows are all zero and may be suppressed without changing rank.
    active={0}
    for lits in clauses:
        s=support(lits)
        if len(s)>a.k or taut(lits):continue
        f=polynomial(lits)
        for S in extsets(n,s,a.k):
            active.update(m|S for m in f)
            if len(active)>a.max_basis:
                raise ValueError("active monomial row cap exceeded")
    mons=sorted(active,key=lambda m:(m.bit_count(),m));index={v:i for i,v in enumerate(mons)}
    R=len(mons);C=stats["generated_columns"]
    packed_bits=min(R,C)*(R+C)
    stats.update({"active_monomial_rows":R,"worst_case_packed_basis_bits":packed_bits})
    if packed_bits>a.max_packed_bits:raise ValueError("packed basis precharge limit exceeded: "+json.dumps(stats,sort_keys=True))
    basis={};origins=[];xor_ops=0
    for cid,lits in enumerate(clauses,1):
        s=support(lits)
        if len(s)>a.k or taut(lits):continue
        f=polynomial(lits)
        for S in extsets(n,s,a.k):
            col=0
            for m in f:col^=1<<index[m|S]
            oldid=len(origins);origins.append((cid,S))
            provenance=1<<oldid
            while col:
                p=col.bit_length()-1
                old=basis.get(p)
                if old is None:basis[p]=(col,provenance);break
                col^=old[0];provenance^=old[1];xor_ops+=1
    if len(origins)!=stats["generated_columns"]:raise AssertionError("column count mismatch")
    rank=len(basis)
    if 0 in basis:
        col,why=basis[0]
        if col!=1:raise AssertionError("pivot zero must be constant")
        cert={"kind":"constant_in_span","terms":[{"clause_id":origins[i][0],"multiplier":encode_mask(origins[i][1])} for i in pop(why)]}
    else:
        # Pivot order is ascending; each equation at p depends only on <p.
        v=1
        for p,(col,_) in sorted(basis.items()):
            if (v&col).bit_count()%2:v^=1<<p
        if not (v&1):raise AssertionError("normalization")
        cert={"kind":"constant_outside_span","dual_support":[encode_mask(mons[i]) for i in pop(v)]}
    stats.update({"rank_producer":rank,"constant_augmented_rank_producer":rank+(0 if 0 in basis else 1),
                  "gaussian_column_xors":xor_ops,"solve_seconds":round(time.monotonic()-t,4)})
    out={"schema":SCHEMA,"binding":binding,"scope":"Boolean certificate only; PV axiom provenance not authenticated by this checker",
         "stats":stats,"certificate":cert}
    Path(a.output).write_text(json.dumps(out,sort_keys=True,indent=2)+"\n")
    print(json.dumps({"certificate_kind":cert["kind"],**stats},sort_keys=True))

def independent_terms(lits,S):
    # Independent checker: direct expansion using positive/negative variable
    # sets, internal multiplier handling explicit, no producer polynomial.
    P={x-1 for x in lits if x>0};N={-x-1 for x in lits if x<0}
    if P&N or any(S>>i&1 for i in P):return
    fixed=S|sum(1<<i for i in N)
    P=sorted(P)
    for j in range(len(P)+1):
        for A in combinations(P,j):yield fixed|sum(1<<i for i in A)

def verify(a):
    n,clauses,binding=stage(a.manifest,a.dimacs)
    data=json.loads(Path(a.certificate).read_text())
    if data.get("schema")!=SCHEMA or data.get("binding")!=binding:raise ValueError("certificate input binding mismatch")
    if data["stats"]["k"]!=a.k:raise ValueError("certificate degree mismatch")
    stats=checked_cost(n,clauses,a.k,a)
    for key in ("n","clauses","basis_monomials","generated_columns","all_literal_multiplier_columns","out_of_order_clauses"):
        if data["stats"].get(key)!=stats[key]:raise ValueError("certificate cost metadata mismatch: "+key)
    cert=data["certificate"];t=time.monotonic();checks=0
    if cert["kind"]=="constant_outside_span":
        if stats["all_literal_multiplier_columns"]>a.max_verify_columns or stats["all_literal_multiplier_columns"]*stats["max_column_expansion_terms"]>a.max_term_visits:
            raise ValueError("independent full multiplier verification cap exceeded")
        ds=[read_mask(m,n,a.k) for m in cert["dual_support"]];dual=set(ds)
        if len(ds)!=len(dual) or 0 not in dual:raise ValueError("dual not normalized or duplicate")
        for cid,lits in enumerate(clauses,1):
            s=support(lits)
            if len(s)>a.k:continue
            # Independently enumerate ALL eligible multipliers, including
            # internal duplicates and zero factors, not producer extsets().
            inside=sorted(s);outside=[i for i in range(n) if i not in s]
            for r in range(len(inside)+1):
                for I in combinations(inside,r):
                    prefix=sum(1<<i for i in I)
                    for j in range(min(a.k-len(s),len(outside))+1):
                        for O in combinations(outside,j):
                            S=prefix|sum(1<<i for i in O)
                            if sum(v in dual for v in independent_terms(lits,S))%2:
                                raise ValueError(f"dual fails actual clause {cid}, multiplier {encode_mask(S)}")
                            checks+=1
        if checks!=stats["all_literal_multiplier_columns"]:raise AssertionError("checker full column count")
    elif cert["kind"]=="constant_in_span":
        residual=set()
        for term in cert["terms"]:
            cid=term["clause_id"]
            if type(cid)!=int or cid<1 or cid>len(clauses):raise ValueError("invalid clause ID")
            S=read_mask(term["multiplier"],n,a.k)
            lits=clauses[cid-1];s=support(lits)
            if len(set(pop(S))|s)>a.k:raise ValueError("multiplier exceeds rank order")
            for v in independent_terms(lits,S):
                if v in residual:residual.remove(v)
                else:residual.add(v)
            checks+=1
        if residual!={0}:raise ValueError("provided derivation does not sum to constant 1")
    else:raise ValueError("unknown certificate kind")
    print(json.dumps({"verified":cert["kind"],"checked_columns_or_derivation_terms":checks,
                      "verification_seconds":round(time.monotonic()-t,4),
                      "rank_metadata_not_independently_verified":True},sort_keys=True))

def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("mode",choices=["solve","verify"])
    p.add_argument("--manifest",required=True);p.add_argument("--dimacs",required=True)
    p.add_argument("--k",type=int,required=True)
    p.add_argument("--output");p.add_argument("--certificate")
    p.add_argument("--max-basis",type=int,default=150000)
    p.add_argument("--max-columns",type=int,default=1000000)
    p.add_argument("--max-packed-bits",type=int,default=1<<30)
    p.add_argument("--max-expansion",type=int,default=1<<16)
    p.add_argument("--max-verify-columns",type=int,default=4000000)
    p.add_argument("--max-term-visits",type=int,default=16000000)
    a=p.parse_args()
    if a.k<0:raise SystemExit("k must be nonnegative")
    if a.mode=="solve":
        if not a.output:raise SystemExit("--output required")
        solve(a)
    else:
        if not a.certificate:raise SystemExit("--certificate required")
        verify(a)
if __name__=="__main__":main()
