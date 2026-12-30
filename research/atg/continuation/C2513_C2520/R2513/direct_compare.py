"""Direct unit-propagation proof for exactly the same guarded chains."""
import sys,json
from ring_to_er import ER,writeproof

def run(source,dest):
 old=json.load(open(source));er=ER(old['cnf'],old['n_input']);er.rup((1,));er.rup((-1,));t=er.rup(())
 size=writeproof(er,dest,t,(),{'comparison':'identical literal CNF from merged proof'})
 print('DIRECT SAME CNF',len(er.rec),'records',size,'bytes',dict(er.stats))
if __name__=='__main__':run(sys.argv[1],sys.argv[2])
