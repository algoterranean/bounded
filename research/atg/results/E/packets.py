"""Finite controls for E. Run with Python 3.10+ without -O."""
from pathlib import Path
from itertools import product
import sys, json
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'baseline'/'Track_A'))
import checks as c
if not __debug__: raise RuntimeError("enable assertions")

def table_copy(s,i,a,b):
    # Read r bits into A while moving both work heads r positions.
    if s==0: return 1,0,0,2,1,1,0
    if s==1:
        if i==3: return 2,a,b,0,0,1,0
        return 1,i,0,2,2,2,0
    if s==2:
        if i==0: return 3,a,b,1,1,1,0
        return 2,a,b,0,0,1,0
    if not a: return 4,a,b,1,1,1,0
    return 3,a,a,1,2,2,0

def table_keep(s,i,a,b):
    if s==0: return 1,0,0,2,1,1,0
    if s==1: return (2 if i==1 else 3),0,0,2,1,1,0
    if s in (2,3):
        return s+2*(i==3),0,0,0 if i==3 else 2,1,1,0
    return (6 if i==0 else s),0,0,0,1,1,0 if i==0 else s-3

def trace(e,F):
    q,rules=c.read_table(e)
    ts=[0]+[1+int(u) for u in F]+[3]
    A={}; B={}; i=j=k=s=cost=0
    for step in range(1,(len(F)+2)**2+1):
        if s==3 and A.get(j,0): cost+=abs(j-k)
        s,A[j],B[k],di,dj,dk,_=rules[((4*s+ts[i])*3+A.get(j,0))*3+B.get(k,0)]
        i=min(len(ts)-1,max(0,i+di-1)); j=max(0,j+dj-1); k=max(0,k+dk-1)
        if s>=q:
            assert s==q and ''.join(str(B[t]-1) for t in range(len(F),2*len(F)))==F
            return cost,step
    raise AssertionError

def instances(h,x,y):
    k=2**h
    col=lambda j,b:h+1+2*j+b
    fill=lambda b:3*h+2-b
    picks=[col(j,b) for j in range(h) for b in range(2)]
    def side(w,rev):
        result=[]
        for i in range(k):
            clause=[-(l+1) if i>>(h-l-1)&1 else l+1 for l in range(h)]
            for j in range(h):
                b=int(w[i*h+j])^rev
                clause.extend([col(j,b),fill(b)])
            result.append(clause)
        return result
    gap=[[-fill(0)],[-fill(1)]]+[picks]*k+[[-a,-b] for a in picks for b in picks if a<b]
    return c.cnf(side(x,0)),c.cnf(gap),c.cnf(side(y,1))

def check_split(h):
    r=h*2**h; m=r//2
    X=['0'*r,'1'*r,'01'*(r//2),'10'*(r//2)]
    W=[''.join(b) for b in product('01',repeat=r)] if h<=2 else X
    if h==2: X=X[:1]
    lens=set(); checked=0
    for x,y in product(X,W):
        data=instances(h,x,y); lens.add(tuple(map(len,data)))
        fs,d=c.parse(''.join(data))
        outs={a[0] for a in product('01',repeat=d)
              if all(any((a[abs(t)-1]=='1')==(t>0) for t in C) for C in fs)}
        assert outs=={str(i//m) for i in range(r) if x[i]!=y[i]}
        checked+=1
    assert len(lens)==1
    return dict(h=h,lengths=next(iter(lens)),pairs=checked,assignments_per_pair=2**d)

# Reference semantics on ordered two-variable components (not a native timing test).
def packet_check(F):
    formula,d=c.parse(F)
    assignments=['00','01','10','11']
    packet='101111'; out=''
    log=[]
    for C in formula:
        if not C: raise ValueError('empty clause')
        base=len(packet)-5
        mask=packet[-4:]
        if abs(C[0]) in (base+2,base+3):
            if not log or '1' not in mask: raise ValueError('skipped or inconsistent')
            out+=assignments[mask.index('1')]
            base+=2; mask='1111'
        if any(abs(t) not in (base,base+1) for t in C): raise ValueError('bad order')
        mask=''.join(str(int(ok=='1' and any((a[abs(t)-base]=='1')==(t>0) for t in C)))
                     for a,ok in zip(assignments,mask))
        packet='1'*base+'0'+mask
        log.append(packet)
    if log:
        if d!=base+1 or '1' not in mask: raise ValueError('bad maximum or inconsistent')
        out+=assignments[mask.index('1')]
    assert c.V(F,out)
    return dict(F=F,n=len(F),v=len(log),packets=log,crossing_bits=sum(map(len,log[:-1])),answer=out)

def main():
    e=c.table(4,table_copy); f=c.table(6,table_keep)
    traces=[]
    for t in (1,2,4,8,16):
        F=c.cnf([[1],[-1,1]]*t); r=len(F)
        cost,steps=trace(e,F)
        assert cost==r*r and steps==3*r+4 and c.run(e,F)==(True,'',steps)
        assert c.run(f,F)==(True,F[0]*r,2*r+3)
        traces.append(dict(r=r,copy=steps,coordinate_charge=cost,retain=2*r+3))
    good=[packet_check(c.cnf(C)) for C in ([[1,2],[1,2]],[[1],[-1,2],[3,4],[-3,4]])]
    bad=0
    for C in ([[1],[3,4],[2]],[[1,-3]],[[1],[-1],[2]],[[3,4]]):
        try: packet_check(c.cnf(C))
        except ValueError: bad+=1
    assert bad==4
    return dict(copy_code_bits=len(e),retention_code_bits=len(f),traces=traces,
                split=[check_split(h) for h in [1,2]],packets=good,bad_schedules_or_inconsistency=bad)
if __name__=='__main__': print(json.dumps(main(),indent=2))
