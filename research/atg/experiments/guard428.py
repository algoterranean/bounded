"""L428 concrete native unreachable payload and finite malformed guard controls."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,cnf,W

def encode(p):
    bits=format(p,'b') if p else ''
    q=len(bits)+2
    def dispatch(s,i,a,b):
        if 1<=s<=len(bits) and (i,a,b)==(0,0,0):
            w=1+int(bits[s-1])
        else:w=a
        return (q+1,w,b,1,1,1,0)
    return table(q,dispatch)

def decode(e):
    rr=read_table(e)
    if rr is None or rr[0]<2:return 0
    q,rows=rr;h=q-2
    xs=[]
    for s in range(1,h+1):
        v=rows[s*36][1]
        if v not in (1,2):return 0
        xs.append(str(v-1))
    if xs and xs[0]!='1':return 0
    p=int(''.join(xs),2) if xs else 0
    return p if encode(p)==e else 0

roundtrips=0; runs=0; guards=0
for p in list(range(300))+[2**j+1 for j in range(1,40)]+[2**64-1]:
    e=encode(p);q,rr=read_table(e)
    assert q==p.bit_length()+2 and decode(e)==p
    roundtrips+=1
    for F in ('',cnf([[1]]),cnf([[-1]]),cnf([[2,-2],[1]]),cnf([[]]),'10101'):
        assert run(e,F)==(False,'',1)
        runs+=1
    assert W(e,'0') and not W(e,'')
    # An illustrative finite guard that fails above a concrete threshold;
    # it is not the true but unprovable nonhalt predicate itself.
    for threshold in (0,1,8,32,65):
        y='0' if decode(e).bit_length()<=threshold else ''
        assert W(e,y)==(p.bit_length()<=threshold)
        guards+=1
assert decode('')==0
print('L428 native payload roundtrips',roundtrips,'identical immediate-reject runs',runs,'guard branch controls',guards)
