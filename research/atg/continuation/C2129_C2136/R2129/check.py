from pathlib import Path
import runpy,itertools
base=Path(__file__).resolve().parents[2]/'C2121_C2128/R2121/check.py'
v=runpy.run_path(str(base))
Q,N,P=v['Q'],v['N'],v['P']
physical,machine=v['physical'],v['machine']
sign,assignment=v['sign'],v['assignment']
good=bad=changed=0
for clauses,asgn in [([[(0,1)]],(1,)),([[(0,0),(1,1)]],(0,0)),([[(1,1)]],(0,1))]:
    F=N.encode_formula(clauses); Fm=Q.mark(F)
    for q in (1,2,3):
      for yes in (False,True):
        E=machine(q,yes); U=Q.mark((1,)*2)
        rec=P.build(E,F,physical(E,F),2,asgn if yes else None)
        z=Q.packet(rec)
        en,un,fn,zn=map(Q.wordnum,(E,U,Fm,z))
        for w in (Q.mark(asgn),Q.mark(()),bytearray()):
          wn=Q.wordnum(w)
          b=int(Q.qnum(en,un,fn,wn,zn))
          raw=sign(zn)+zn*((1+b)%2)
          compact=sign(zn)
          if b:
            assert raw==compact
            good+=1
          else:
            assert raw!=compact
            bad+=1
        if not yes:
          # Earlier NO is valid on empty w but invalid on a true challenge.
          # Replacing a syntactically similar Q with a changed challenge is
          # not allowed by exact prefix matching.
          wn=Q.wordnum(Q.mark(asgn))
          assert Q.qnum(en,un,fn,0,zn) and not Q.qnum(en,un,fn,wn,zn)
          assert sign(zn)+zn*((1+int(Q.qnum(en,un,fn,wn,zn)))%2)!=sign(zn)
          changed+=1
print('genuine actual guarded source replay',good,'passing and',bad,'nonpassing; forged prior-argument replacement rejected',changed)
