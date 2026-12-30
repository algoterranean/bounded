"""AC-canonical compilation of *the same* paid ring source.
Associative/commutative rewrites receive literally the same circuit.
This is an alternative arithmetic representation, with external AC semantic equivalence.
"""
import sys,pathlib,json,time
PREV=pathlib.Path(__file__).resolve().parents[2]/'C2513_C2520'/'R2513';sys.path.insert(0,str(PREV))
from ring_to_er import *
from replay_ring import load

def normalize(e):
 if e[0] in ('r','c'):return e
 op=e[0];a=normalize(e[1]);b=normalize(e[2]);f={'a':A,'m':M,'s':S}[op]
 if op=='s':return S(a,b)
 def fs(x):return fs(x[1])+fs(x[2]) if x[0]==op else [x]
 terms=sorted(fs(a)+fs(b),key=repr)
 t=terms[-1]
 for x in reversed(terms[:-1]):t=f(x,t)
 return t
class CanonicalCompiler(Compiler):
 def expr(self,e):return super().expr(normalize(e))

def run(source,dest):
 b,t=load(source,81);E=ER([],b.n);start=time.time();c=CanonicalCompiler(b,E);out,used=c.compile(t);term=E.rup((out.flags[0],));size=writeproof(E,dest,term,(out.flags[0],),{'representation':'AC canonical arithmetic circuits','source':str(pathlib.Path(source).name),'used':used,'modulus':b.mod})
 print('CANONICAL',source,'used',used,'ER records',len(E.rec),'bytes',size,'seconds',round(time.time()-start,2),dict(E.stats),flush=True)
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
