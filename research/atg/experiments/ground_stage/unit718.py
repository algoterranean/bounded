#!/usr/bin/env python3
"""Exact native two-work-tape fixed-control unit-CNF solver, R718."""
from pathlib import Path
import sys,json,itertools,hashlib
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,cnf,parse,V

PREFIXES=['','0','1','00','01','10','11']
PHASES=[('OUT0',0),('OUT1',0),('SIGN',0),('CLOSE',0),
        ('FIRST',1),('FIRST',2),('STROKES',1),('STROKES',2)]
STATES=[('INIT',),('REWIND',),('OUTPUT',)]+[(ph,sg,pre) for ph,sg in PHASES for pre in PREFIXES]
IDS={s:i for i,s in enumerate(STATES)}
Q=len(STATES); ACC=Q; REJ=Q+1
def transition(state,inp,a,b):
    s=STATES[state]
    def row(dest,wa=a,wb=b,di=1,da=1,db=1,app=0):
        return (IDS[dest] if isinstance(dest,tuple) else dest,wa,wb,di,da,db,app)
    def reject():return row(REJ)
    if s==('INIT',):
        return row(('OUT0',0,''),wb=2,di=2) if (inp,a,b)==(0,0,0) else reject()
    if s==('REWIND',):
        if b==1:return row(s,da=0,db=0)
        if b==2:return row(('CLOSE',0,''))
        return reject()
    if s==('OUTPUT',):
        if inp!=3:return reject()
        if b==0:return row(ACC)
        if b!=1:return reject()
        return row(s,da=2,db=2,app=2 if a==2 else 1)
    ph,sg,pre=s
    if inp==3:
        if pre or ph not in ('OUT0','OUT1') or b!=2:return reject()
        return row(ACC) if ph=='OUT0' else row(('OUTPUT',),da=2,db=2)
    if inp not in (1,2):return reject()
    bit=str(inp-1);t=pre+bit
    # First bit after any completed stroke: actually mark current positive
    # work index in B. Origin is never marked because only STROKES uses this.
    wb=b
    if ph=='STROKES' and not pre:
        if b==2:return reject()
        wb=1
    if len(t)<3:return row((ph,sg,t),wb=wb,di=2)
    # Complete token; every successful case consumes its third input bit.
    if ph in ('OUT0','OUT1') and t=='000':
        if b!=2:return reject()
        return row(('SIGN',0,''),di=2)
    if ph=='SIGN' and t in ('010','011'):
        if b!=2:return reject()
        return row(('FIRST',2 if t=='010' else 1,''),di=2)
    if ph=='FIRST' and t=='100':
        if b!=2:return reject()
        return row(('STROKES',sg,''),di=2,da=2,db=2)
    if ph=='STROKES' and t=='100':
        if b!=1:return reject()
        return row(('STROKES',sg,''),di=2,da=2,db=2)
    if ph=='STROKES' and t=='101':
        if b!=1 or a not in (0,sg):return reject()
        return row(('REWIND',),wa=sg,di=2,da=0,db=0)
    if ph=='CLOSE' and t=='001':
        if b!=2:return reject()
        return row(('OUT1',0,''),di=2)
    return reject()
def compile_native(pad=0):
    q=Q+pad
    def tr(s,i,a,b):
        if s>=Q:return q+1,a,b,1,1,1,0
        d,*r=transition(s,i,a,b)
        if d>=Q:d=q+(d-Q)
        return d,*r
    e=table(q,tr)
    assert read_table(e)[0]==q
    return e

def expected(F):
    # Separate original parser/verification, not derived from controller.
    try:clauses,m=parse(F)
    except ValueError:return None
    if any(len(c)!=1 for c in clauses):return None
    signs={}
    for (v,) in clauses:
        j=abs(v);sg=(v>0)
        if j in signs and signs[j]!=sg:return None
        signs[j]=sg
    a=''.join('1' if signs.get(j,False) else '0' for j in range(1,m+1))
    tau=2 if not clauses else len(F)+sum(abs(c[0]) for c in clauses)+m+3
    assert V(F,a)
    return a,tau
def checks(e):
    count=success=0
    tests=['']
    for k in range(1,5):
        tests.extend(cnf([[v] for v in seq]) for seq in itertools.product((-3,-2,-1,1,2,3),repeat=k))
    # Nonunit/empty clauses, boundary cases, double signs, no stroke and spare token.
    tests.extend([cnf([[]]),cnf([[1,2]]),cnf([[1],[]]),cnf([[1,1]]),
                  '000010101001','000010100111001','000010100101','0','00','111',
                  cnf([[1]])+'0',cnf([[1]])+cnf([[2,3]])])
    U=cnf([[1],[-3]])
    tests.extend(U[:i]+('1' if U[i]=='0' else '0')+U[i+1:] for i in range(len(U)))
    tests.extend(U[:i] for i in range(len(U)))
    tests.extend(cnf(cs) for cs in ([[100]], [[-100]], [[3],[-1000],[3]],
                                    [[10000]], [[-10000],[3],[10000]],
                                    [[200],[-2],[199],[-2000],[200]]))
    for F in tests:
        x=expected(F);ok,a,t=run(e,F)
        # malformed/contradictory inputs may reject early; no emitted output claimed.
        if x is None:assert not ok,(F,a,t)
        else:
            assert (ok,a,t)==(True,*x),(len(F),x,(ok,a,t))
            assert V(F,a) and t<=(len(F)+2)**2
            success+=1
        count+=1
    return count,success
def main():
    cert=[]
    for pad in (0,7):
        e=compile_native(pad);cnt,success=checks(e)
        cert.append(dict(pad=pad,live_states=Q+pad,raw_length=len(e),raw_sha256=hashlib.sha256(e.encode()).hexdigest(),cases=cnt,genuine_accepts=success))
    e=compile_native()
    (P/'unit718_table.bits').write_text(e+'\n')
    (P/'unit718_certificate.json').write_text(json.dumps(dict(schema='unit718-native-v1',raw_table_file='unit718_table.bits',states=[list(s) for s in STATES],tests=cert),indent=2)+'\n')
    print('R718',Q,'live states; exact actual native tests',cert)
if __name__=='__main__':main()
