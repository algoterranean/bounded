#!/usr/bin/env python3
"""Actual native fixed-control solver: mixed variables restricted to first r names."""
from pathlib import Path
import sys,json,itertools,hashlib,random,argparse
P=Path(__file__).resolve().parent
sys.path.insert(0,str(P.parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,cnf,parse,V
ACC='accept';REJ='reject'; INIT=('INIT',)
def build(r):
    assert 0<=r<=2
    full=(1<<(1<<r))-1
    def litmask(j,sg):
        assert 1<=j<=r
        return sum(1<<a for a in range(1<<r) if bool(a>>(j-1)&1)==(sg==2))
    def par(ph,G,C=0,sg=0,k=0,pre=''):return ('PAR',ph,G,C,sg,k,pre)
    def row(s,inp,a,b):
        def out(dest,wa=a,wb=b,di=1,da=1,db=1,app=0):return dest,wa,wb,di,da,db,app
        def reject():return out(REJ)
        if s==INIT:
            return out(par('OUT0',full),wb=2,di=2) if (inp,a,b)==(0,0,0) else reject()
        if s[0]=='REWIND':
            _,G,C=s
            if b==1:return out(s,da=0,db=0)
            if b==2:return out(par('BETWEEN',G,C))
            return reject()
        if s[0]=='OUTPUT':
            _,choice,k=s
            if inp!=3:return reject()
            if b==0:return out(ACC)
            if b!=1:return reject()
            bit=bool(choice>>(k-1)&1) if k<=r else (a==2)
            return out(('OUTPUT',choice,min(k+1,r+1)),da=2,db=2,app=2 if bit else 1)
        _,ph,G,C,sg,k,pre=s
        if inp==3:
            if pre or ph not in ('OUT0','OUT1') or b!=2:return reject()
            if ph=='OUT0':return out(ACC)
            choice=(G&-G).bit_length()-1
            return out(('OUTPUT',choice,1),da=2,db=2)
        if inp not in (1,2):return reject()
        t=pre+str(inp-1);wb=b
        if ph=='STROKES' and not pre:
            if b==2:return reject()
            wb=1
        if len(t)<3:return out(par(ph,G,C,sg,k,t),wb=wb,di=2)
        if ph in ('OUT0','OUT1') and t=='000':
            return out(par('BETWEEN',G),di=2) if b==2 else reject()
        if ph=='BETWEEN':
            if b!=2:return reject()
            if t in ('010','011'):
                return out(par('FIRST',G,C,2 if t=='010' else 1),di=2)
            if t=='001' and C:
                return out(par('OUT1',C),di=2)
            return reject()
        if ph=='FIRST' and t=='100':
            if b!=2:return reject()
            return out(par('STROKES',G,C,sg,1),di=2,da=2,db=2)
        if ph=='STROKES' and t=='100':
            if b!=1:return reject()
            return out(par('STROKES',G,C,sg,min(k+1,r+1)),di=2,da=2,db=2)
        if ph=='STROKES' and t=='101':
            if b!=1:return reject()
            if k<=r:
                C|=G&litmask(k,sg);wa=a
            else:
                if a not in (0,sg):return reject()
                C=G;wa=sg
            return out(('REWIND',G,C),wa=wa,di=2,da=0,db=0)
        return reject()
    # Exact reachable closure over *all* 36 physical scan symbols; no assumption
    # that a synthetically possible scan is actually reachable on particular F.
    states=[INIT];ids={INIT:0};rows=[]
    for s in states:
        for i,a,b in itertools.product(range(4),range(3),range(3)):
            d,*acts=row(s,i,a,b)
            if d not in (ACC,REJ) and d not in ids:ids[d]=len(states);states.append(d)
            rows.append((d,*acts))
    q=len(states)
    def compile_native(pad=0):
        n=q+pad
        def tr(s,i,a,b):
            if s>=q:return n+1,a,b,1,1,1,0
            d,*acts=rows[((s*4+i)*3+a)*3+b]
            return (n if d==ACC else n+1 if d==REJ else ids[d]),*acts
        e=table(n,tr);assert read_table(e)[0]==n
        return e
    return states,compile_native

def expected(F,r):
    try:fs,m=parse(F)
    except ValueError:return None
    high={};lowclauses=[]
    for cl in fs:
        if not cl:return None
        low=[]
        for v in cl:
            j=abs(v);b=v>0
            if j>r:
                if j in high and high[j]!=b:return None
                high[j]=b
            else:low.append(v)
        if len(low)==len(cl):lowclauses.append(low)
    choice=next((x for x in range(1<<r) if all(any(bool(x>>(abs(v)-1)&1)==(v>0) for v in cl) for cl in lowclauses)),None)
    if choice is None:return None
    a=''.join(str(int(bool(choice>>(j-1)&1) if j<=r else high.get(j,False))) for j in range(1,m+1))
    assert V(F,a)
    tau=2 if not fs else len(F)+sum(abs(v) for cl in fs for v in cl)+m+3
    return a,tau

def run_parsed(parsed,F):
    # Actual serialized rows, same physical semantics as baseline.run;
    # parse table once for a suite rather than reparsing a 1MB+ table per F.
    q,rules=parsed;tape=[0]+[int(x)+1 for x in F]+[3]
    A={};B={};s=i=j=k=0;out=[]
    for t in range(1,(len(F)+2)**2+1):
        s,A[j],B[k],di,dj,dk,x=rules[((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)]
        i=min(len(tape)-1,max(0,i+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1)
        if x:out.append(str(x-1))
        if s>=q:return s==q,''.join(out),t
    return False,''.join(out),t

def tests(r):
    out=['',cnf([[]]),cnf([[1],[]]),'000010101001','000010100111001','0','00','111']
    # All length1/2 clauses over ±1,±2 and all ordered pairs of those clauses.
    signs=(-2,-1,1,2)
    clauses=[(v,) for v in signs]+list(itertools.product(signs,repeat=2))
    out.extend(cnf([a]) for a in clauses)
    out.extend(cnf([a,b]) for a in clauses for b in clauses)
    rng=random.Random(726+r)
    for _ in range(350):
        fs=[[rng.choice((-5,-4,-3,-2,-1,1,2,3,4,5)) for _ in range(rng.randint(1,4))] for _ in range(rng.randint(1,5))]
        out.append(cnf(fs))
    U=cnf([[1,-2],[3]])
    out.extend(U[:i]+('1' if U[i]=='0' else '0')+U[i+1:] for i in range(len(U)))
    out.extend(U[:i] for i in range(len(U)))
    # Large sparse high names, sign conflicts, mixed prefix-only SAT/UNSAT.
    for fs in ([[10000,1],[-1000,2],[10000,-2]],[[10000,-10000]],[[1,2],[-1],[-2]],
               [[1,2],[-1,2],[1,-2]],[[1],[-1]],[[1,1000],[-1,1000],[2,-4000]],
               [[-10000],[-10000,10001]],[[2,-2],[3,1],[-1,4]]):out.append(cnf(fs))
    return out

def main():
    ap=argparse.ArgumentParser();ap.add_argument('--r',type=int,nargs='*',default=[0,1,2]);args=ap.parse_args()
    for r in args.r:
        states,compile_native=build(r);e=compile_native();parsed=read_table(e)
        cnt=succ=0
        for F in tests(r):
            x=expected(F,r);a=run_parsed(parsed,F)
            if x is None:assert not a[0],(r,F,a)
            else:
                assert a==(True,*x),(r,len(F),a,x)
                assert V(F,a[1]) and a[2]<=(len(F)+2)**2
                succ+=1
            cnt+=1
        # Separate baseline run, including unreachable padding, on selected cases.
        e2=compile_native(3)
        for F in ['',cnf([[1]]),cnf([[1,7],[-3,2]]),cnf([[1],[-1]]),cnf([[3,-3]])]:
            x=expected(F,r)
            for code in (e,e2):
                a=run(code,F)
                if x is None:assert not a[0]
                else:assert a==(True,*x)
        (P/f'unate726_r{r}.bits').write_text(e+'\n')
        cert=dict(schema='unate726-native-v1',r=r,states=len(states),raw_length=len(e),sha256=hashlib.sha256(e.encode()).hexdigest(),cases=cnt,genuine_accepts=succ,baseline_pad_cases=10)
        (P/f'unate726_r{r}_certificate.json').write_text(json.dumps(cert,indent=2)+'\n')
        print('R726:',cert,flush=True)
if __name__=='__main__':main()
