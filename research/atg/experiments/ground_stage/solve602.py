"""Independent DIMACS SAT-witness generation and literal verification.

Input is the E597 manifest's actual DIMACS export. This checks clauses
mechanically, not the authenticity of their PV axiom provenance (separate
Z601 audit). An UNSAT return from the search backend is diagnostic only;
a checked refutation is required to extract any bare PV proof.
"""
from pathlib import Path
import hashlib,json,sys
def parse(path):
 raw=Path(path).read_bytes(); n=m=None;clauses=[];pending=[]
 for line in raw.decode('ascii').splitlines():
  st=line.strip()
  if not st or st.startswith('c'):continue
  if st.startswith('p'):
   if n is not None:raise ValueError('multiple headers')
   p,fmt,ns,ms=st.split()
   if p!='p' or fmt!='cnf':raise ValueError('not DIMACS CNF')
   n,m=int(ns),int(ms)
   if n<0 or m<0:raise ValueError('negative size')
   continue
  if n is None:raise ValueError('clause before header')
  for field in st.split():
   v=int(field)
   if v==0:clauses.append(tuple(pending));pending=[]
   else:
    if abs(v)>n:raise ValueError('literal out of range')
    pending.append(v)
 if n is None or pending or len(clauses)!=m:raise ValueError('incomplete/problem header mismatch')
 return raw,n,clauses
def check(n,clauses,assignment):
 assert len(assignment)==n
 assert all(type(v) is bool for v in assignment)
 for i,clause in enumerate(clauses):
  if not any(assignment[abs(v)-1]==(v>0) for v in clause):
   raise ValueError(f'unsatisfied clause {i+1}: {clause}')
 return len(clauses)
def solve(n,clauses):
 from sympy.logic.algorithms.dpll2 import dpll_satisfiable
 from sympy.assumptions.cnf import EncodedCNF
 # Symbol values are variable integers 1..n, matching the exact literal IDs.
 if any(not C for C in clauses):return None
 if not clauses:return [False]*n
 E=EncodedCNF();E.data=[set(C) for C in clauses];E.encoding={i:i for i in range(1,n+1)};E._symbols=list(range(1,n+1))
 model=dpll_satisfiable(E)
 if model is False:return None
 return [bool(model.get(i,False)) for i in range(1,n+1)]
def main():
 if len(sys.argv)!=3:raise SystemExit('usage: solve602.py stage.cnf model.json')
 raw,n,C=parse(sys.argv[1]);out=Path(sys.argv[2]);a=solve(n,C)
 if a is None:
  print('backend UNSAT diagnostic only; no checked refutation, no PV proof claim')
  return 2
 k=check(n,C,a);obj=dict(schema='literal-sat-witness-v1',dimacs_sha256=hashlib.sha256(raw).hexdigest(),variables=n,clauses=k,values=a)
 out.write_text(json.dumps(obj,separators=(',',':'))+'\n')
 # Independently reload the persisted signed literal assignment and check.
 reloaded=json.loads(out.read_text());assert reloaded['dimacs_sha256']==hashlib.sha256(raw).hexdigest()
 assert check(n,C,reloaded['values'])==k
 print('SAT certificate verified:',n,'variables;',k,'clauses; SHA256',obj['dimacs_sha256'])
 return 0
if __name__=='__main__':raise SystemExit(main())
