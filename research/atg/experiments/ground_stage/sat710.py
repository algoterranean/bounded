#!/usr/bin/env python3
"""Optional native libz3 SAT backend; independently check every literal."""
import ctypes as C,json,hashlib,sys
from pathlib import Path
from solve602 import parse,check
P=C.c_void_p; I=C.c_int; U=C.c_uint; B=C.c_bool; S=C.c_char_p
L=C.CDLL('libz3.so.4')
def api(n,r,ts):
 f=getattr(L,'Z3_'+n);f.restype=r;f.argtypes=ts;return f
mk_config=api('mk_config',P,[]);del_config=api('del_config',None,[P])
mk_context=api('mk_context',P,[P]);del_context=api('del_context',None,[P])
mk_string_symbol=api('mk_string_symbol',P,[P,S]);mk_bool_sort=api('mk_bool_sort',P,[P])
mk_const=api('mk_const',P,[P,P,P]);mk_not=api('mk_not',P,[P,P]);mk_or=api('mk_or',P,[P,U,C.POINTER(P)])
mk_false=api('mk_false',P,[P]);mk_tactic=api('mk_tactic',P,[P,S])
tactic_inc_ref=api('tactic_inc_ref',None,[P,P]);tactic_dec_ref=api('tactic_dec_ref',None,[P,P])
mk_solver_from_tactic=api('mk_solver_from_tactic',P,[P,P])
solver_inc_ref=api('solver_inc_ref',None,[P,P]);solver_dec_ref=api('solver_dec_ref',None,[P,P])
solver_assert=api('solver_assert',None,[P,P,P]);solver_check=api('solver_check',I,[P,P])
solver_get_model=api('solver_get_model',P,[P,P]);model_inc_ref=api('model_inc_ref',None,[P,P]);model_dec_ref=api('model_dec_ref',None,[P,P])
model_eval=api('model_eval',B,[P,P,P,B,C.POINTER(P)]);get_bool_value=api('get_bool_value',I,[P,P])
def solve(n,cs):
 cfg=mk_config();ctx=mk_context(cfg);del_config(cfg);sort=mk_bool_sort(ctx)
 pos=[None]+[mk_const(ctx,mk_string_symbol(ctx,('v'+str(i)).encode()),sort) for i in range(1,n+1)]
 neg=[None]+[mk_not(ctx,t) for t in pos[1:]]
 t=mk_tactic(ctx,b'sat');tactic_inc_ref(ctx,t);slv=mk_solver_from_tactic(ctx,t);solver_inc_ref(ctx,slv)
 for clause in cs:
  xs=[pos[x] if x>0 else neg[-x] for x in clause]
  q=(mk_false(ctx) if not xs else xs[0] if len(xs)==1 else mk_or(ctx,len(xs),(P*len(xs))(*xs)))
  solver_assert(ctx,slv,q)
 r=solver_check(ctx,slv)
 if r!=1:
  print('native solver diagnostic only',r);return None
 m=solver_get_model(ctx,slv);model_inc_ref(ctx,m);a=[]
 for x in pos[1:]:
  v=P();assert model_eval(ctx,m,x,True,C.byref(v));b=get_bool_value(ctx,v);assert b in (-1,1);a.append(b==1)
 model_dec_ref(ctx,m);solver_dec_ref(ctx,slv);tactic_dec_ref(ctx,t);del_context(ctx)
 return a
if __name__=='__main__':
 raw,n,cs=parse(sys.argv[1]);a=solve(n,cs)
 if a is None:sys.exit(2)
 check(n,cs,a)
 obj=dict(schema='literal-sat-witness-v1',dimacs_sha256=hashlib.sha256(raw).hexdigest(),variables=n,clauses=len(cs),values=a)
 Path(sys.argv[2]).write_text(json.dumps(obj,separators=(',',':'))+'\n')
 assert check(n,cs,json.loads(Path(sys.argv[2]).read_text())['values'])==len(cs)
 print('R710 native libz3 SAT witness independently checked:',n,len(cs),obj['dimacs_sha256'])
