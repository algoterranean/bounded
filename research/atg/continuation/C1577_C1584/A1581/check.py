from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1553_C1560"/"D1553"/"factory.py"
spec=importlib.util.spec_from_file_location("a1581_native",P)
D=importlib.util.module_from_spec(spec);sys.modules[spec.name]=D;spec.loader.exec_module(D)
enc,parse,mark,unmark,verify=D.enc,D.parse,D.mark,D.unmark,D.verify
T=enc((((0,1),(0,0)),))
runs=collisions=transports=branches=0
for tm in (0,1):
  for unit in (0,1):
    X=(T,enc((((0,unit),),)))
    E,run,(dec,b)=D.make(X,(1,tm))
    G=D.F(0,dec[0])
    pref,t=run(G);runs+=1;assert pref
    # First marked tag bit (variable zero) is unconstrained by G.
    g0=mark((0,0));g1=mark((1,0))
    assert verify(G,g0) and verify(G,g1)
    # Same exact terminal raw word for either semantic prior choice;
    # code bits and physical time produce actual tautological noise.
    H0=D.F(1,dec[1],(t%2,E[-2]))
    H1=D.F(1,dec[1],(t%2,E[-2]))
    assert H0==H1
    wbad=mark((0,1-unit));wgood=mark((0,unit))
    assert not verify(H0,wbad) and verify(H1,wgood)
    ret,_=run(H0);runs+=1;assert ret==bool(tm)
    # Invalid-prefix final pair passes either sign, via valid witness word only.
    assert verify(H0,wgood) if ret else not verify(H0,wbad)
    collisions+=1
  # Disjunctive routing through prefix bit: unsat/sat terminal branches
  # of actual restricted residual, exact original variable namespace.
  for R in (T,enc((((0,1),),)),enc((((0,0),),))):
    E,run,(dec,b)=D.make((T,R),(1,tm))
    G=D.F(0,dec[0]);pref,t=run(G);runs+=1;assert pref
    H=[]
    for a in (0,1):
      prefix=mark((a,0));assert verify(G,prefix)
      core=enc(tuple(parse(R))+(((0,a),),))
      q=D.F(1,core,(t%2,E[-2],a))
      ret,_=run(q);runs+=1;assert ret==bool(tm)
      assert not verify(q,mark(()))
      H.append((q,ret));branches+=1
    for rw in D.allw(R):
      a=unmark(rw)[0]
      q,ret=H[a]
      w=mark((0,)+unmark(rw));assert verify(q,w)
      assert verify(q,w) if ret else not verify(q,mark(()))
      transports+=1
print(dict(fresh_native_runs=runs,terminal_collisions=collisions,terminal_branch_runs=branches,terminal_witness_transports=transports))
