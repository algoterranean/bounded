#!/usr/bin/env python3
"""G607 exact extension of a checked fixed-order G599 dual across stable CNF stages.

The certificate is about extension of ONE old dual, not existence of another
dual or stage SAT. No PV authentication follows from syntactic prefix checks.
"""
import argparse,json,time
from itertools import combinations
from math import comb
from pathlib import Path
from types import SimpleNamespace
import macaulay599 as m

SCHEMA="g607-dual-extension-v1"

def ctx(a,old):
    stem="old" if old else "new"
    return SimpleNamespace(manifest=getattr(a,stem+"_manifest"),dimacs=getattr(a,stem+"_dimacs"),
        k=a.k, max_basis=a.max_basis,max_columns=a.max_columns,max_packed_bits=a.max_packed_bits,
        max_expansion=a.max_expansion,max_term_visits=a.max_term_visits,max_verify_columns=a.max_verify_columns)

def read(a):
    oc=ctx(a,True); nc=ctx(a,False)
    n0,c0,b0=m.stage(oc.manifest,oc.dimacs);n,c,b=m.stage(nc.manifest,nc.dimacs)
    o=json.loads(Path(oc.manifest).read_text());v=json.loads(Path(nc.manifest).read_text())
    if n0>n or c[:len(c0)]!=c0 or v["variables"][:n0]!=o["variables"] or v["clauses"][:len(c0)]!=o["clauses"]:
        raise ValueError("new stage is not literal stable prefix extension")
    if "records" in o and v.get("records",[])[:len(o["records"])]!=o["records"]:
        raise ValueError("actual source record prefix not stable")
    oc.certificate=a.old_certificate
    m.verify(oc)
    d=json.loads(Path(a.old_certificate).read_text())
    if d["certificate"]["kind"]!="constant_outside_span":raise ValueError("old input is not a dual")
    dual={m.read_mask(z,n0,a.k) for z in d["certificate"]["dual_support"]}
    binding={"old":b0,"new":b,"old_certificate_sha256":m.digest(a.old_certificate)}
    return n0,c0,n,c,dual,binding,nc

def bits(I):return sum(1<<i for i in I)
def new_extsets(n,n0,s,k,old_clause):
    if not old_clause:
        yield from m.extsets(n,s,k);return
    # Only previously unchecked multipliers: at least one genuinely new var.
    A=[i for i in range(n0) if i not in s]
    B=list(range(n0,n))
    lim=k-len(s)
    for p in range(1,min(lim,len(B))+1):
        for I in combinations(B,p):
            pref=bits(I)
            for q in range(min(lim-p,len(A))+1):
                for J in combinations(A,q):yield pref|bits(J)

def columns(n0,c0,n,c,k):
    # Prioritize truly added clauses for direct diagnostics, then old clauses
    # with previously absent multipliers, without losing any constraint.
    for cid in list(range(len(c0)+1,len(c)+1))+list(range(1,len(c0)+1)):
        lits=c[cid-1];s=m.support(lits)
        if len(s)>k or m.taut(lits):continue
        f=m.polynomial(lits)
        for S in new_extsets(n,n0,s,k,cid<=len(c0)):
            yield cid,S,[u|S for u in f]

def precharge(a,n0,c0,n,c):
    def count(N,clauses,raw=False):
        val=0;expand=1
        for lits in clauses:
            r=len(m.support(lits))
            if r>a.k or (not raw and m.taut(lits)):continue
            q=sum(comb(N-r,j) for j in range(min(N-r,a.k-r)+1))
            val+=q*((1<<r) if raw else 1);expand=max(expand,1<<r)
        return val,expand
    old,e0=count(n0,c0);new,e=count(n,c)
    inc=new-old
    raw=count(n,c,True)[0]
    if inc<0:raise ValueError("negative incremental column count")
    stat={"old_n":n0,"new_n":n,"old_clauses":len(c0),"new_clauses":len(c),
          "k":a.k,"skipped_preverified_old_only_columns":old,
          "incremental_columns":inc,"full_generated_columns":new,
          "full_literal_multiplier_columns":raw,"expansion_term_bound":e,
          "max_columns":a.max_columns,"max_basis":a.max_basis,
          "max_packed_bits":a.max_packed_bits,"max_term_visits":a.max_term_visits}
    if inc>a.max_columns or inc*e>a.max_term_visits or e>a.max_expansion:
        raise ValueError("incremental column/term cap exceeded: "+json.dumps(stat,sort_keys=True))
    return stat

def solve(a):
    n0,c0,n,c,dual,binding,nc=read(a)
    stat=precharge(a,n0,c0,n,c);start=time.monotonic()
    newrows=set();origins=[]
    for _,_,terms in columns(n0,c0,n,c,a.k):
        newrows.update(u for u in terms if u>>n0)
        if len(newrows)>a.max_basis:raise ValueError("active new moment cap exceeded")
    mons=sorted(newrows,key=lambda v:(v.bit_count(),v));ix={v:i for i,v in enumerate(mons)}
    R=len(mons);C=stat["incremental_columns"]
    packed=min(R,C)*(R+C)
    stat.update({"active_new_moment_rows":R,"packed_basis_bits_bound":packed})
    if packed>a.max_packed_bits:raise ValueError("incremental packed cap exceeded: "+json.dumps(stat,sort_keys=True))
    basis={};bad=None;ops=0
    for cid,S,terms in columns(n0,c0,n,c,a.k):
        v=0;b=0
        for u in terms:
            if u>>n0:v^=1<<ix[u]
            else:b^=int(u in dual)
        why=1<<len(origins);origins.append((cid,S))
        while v:
            p=v.bit_length()-1
            if p not in basis:basis[p]=(v,b,why);break
            w,z,q=basis[p];v^=w;b^=z;why^=q;ops+=1
        if not v and b:bad=why;break
    if bad is not None:
        cert={"kind":"old_dual_nonextension",
              "terms":[{"clause_id":origins[i][0],"multiplier":m.encode_mask(origins[i][1])} for i in m.pop(bad)]}
    else:
        if len(origins)!=C:raise AssertionError("incremental column count mismatch")
        v=0
        for p,(row,b,_) in sorted(basis.items()):
            if ((v&row).bit_count()%2)^b:v^=1<<p
        cert={"kind":"old_dual_extended","new_moment_support":[m.encode_mask(mons[i]) for i in m.pop(v)]}
    stat.update({"processed_incremental_columns":len(origins),"projected_rank_so_far":len(basis),
                 "projection_xors":ops,"seconds":round(time.monotonic()-start,4)})
    out={"schema":SCHEMA,"binding":binding,"stats":stat,"certificate":cert,
         "scope":"extension of this fixed old dual only; actual PV authority and all-stage rank separate"}
    Path(a.output).write_text(json.dumps(out,sort_keys=True,indent=2)+"\n")
    print(json.dumps({"kind":cert["kind"],**stat},sort_keys=True))

def verify(a):
    n0,c0,n,c,dual,binding,nc=read(a)
    d=json.loads(Path(a.certificate).read_text())
    if d.get("schema")!=SCHEMA or d.get("binding")!=binding or d["stats"]["k"]!=a.k:raise ValueError("extension certificate binding mismatch")
    cert=d["certificate"];t=time.monotonic();checks=0
    if cert["kind"]=="old_dual_nonextension":
        residual=set()
        for z in cert["terms"]:
            cid=z["clause_id"]
            if type(cid)!=int or not 1<=cid<=len(c):raise ValueError("bad clause ID")
            S=m.read_mask(z["multiplier"],n,a.k)
            lits=c[cid-1]
            if len(set(m.pop(S))|m.support(lits))>a.k:raise ValueError("scope exceeds order")
            for u in m.independent_terms(lits,S):
                if u in residual:residual.remove(u)
                else:residual.add(u)
            checks+=1
        if any(u>>n0 for u in residual) or sum(u in dual for u in residual)%2!=1:
            raise ValueError("no old-only odd λ relation")
        print(json.dumps({"verified":cert["kind"],"terms":checks,
                          "old_only_residual":[m.encode_mask(u) for u in sorted(residual)],
                          "seconds":round(time.monotonic()-t,4)},sort_keys=True))
    elif cert["kind"]=="old_dual_extended":
        L=[m.read_mask(z,n,a.k) for z in cert["new_moment_support"]]
        if len(L)!=len(set(L)) or any(not u>>n0 for u in L):raise ValueError("new moments must genuinely involve new variables")
        total_dual=dual|set(L)
        # Independent literal checker, enumerating all new stage columns,
        # including unmodified old constraints and internal zero/duplicates.
        stats=precharge(a,n0,c0,n,c)
        if stats["full_literal_multiplier_columns"]>a.max_verify_columns or stats["full_literal_multiplier_columns"]*stats["expansion_term_bound"]>a.max_term_visits:
            raise ValueError("full extension verification cap exceeded")
        for cid,lits in enumerate(c,1):
            s=sorted(m.support(lits))
            if len(s)>a.k:continue
            other=[i for i in range(n) if i not in s]
            for r in range(len(s)+1):
                for I in combinations(s,r):
                    pref=bits(I)
                    for p in range(min(a.k-len(s),len(other))+1):
                        for J in combinations(other,p):
                            S=pref|bits(J)
                            if sum(u in total_dual for u in m.independent_terms(lits,S))%2:
                                raise ValueError(f"extension fails clause {cid}, multiplier {m.encode_mask(S)}")
                            checks+=1
        if checks!=stats["full_literal_multiplier_columns"]:raise AssertionError("full extension verification count")
        print(json.dumps({"verified":cert["kind"],"all_literal_multipliers":checks,
                          "old_moments_preserved":True,"seconds":round(time.monotonic()-t,4)},sort_keys=True))
    else:raise ValueError("unknown extension kind")

def main():
    p=argparse.ArgumentParser(description=__doc__);p.add_argument("mode",choices=["solve","verify"])
    for side in ("old","new"):
        p.add_argument(f"--{side}-manifest",required=True);p.add_argument(f"--{side}-dimacs",required=True)
    p.add_argument("--old-certificate",required=True);p.add_argument("--k",type=int,required=True)
    p.add_argument("--output");p.add_argument("--certificate")
    p.add_argument("--max-basis",type=int,default=150000);p.add_argument("--max-columns",type=int,default=1000000)
    p.add_argument("--max-packed-bits",type=int,default=1<<30);p.add_argument("--max-expansion",type=int,default=1<<16)
    p.add_argument("--max-verify-columns",type=int,default=4000000);p.add_argument("--max-term-visits",type=int,default=16000000)
    a=p.parse_args()
    if a.k<0:raise SystemExit("k must be nonnegative")
    if a.mode=="solve":
        if not a.output:raise SystemExit("--output required")
        solve(a)
    else:
        if not a.certificate:raise SystemExit("--certificate required")
        verify(a)
if __name__=="__main__":main()
