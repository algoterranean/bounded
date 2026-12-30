"""Exact degree-bounded sparse PC closure, with replay of all inferred lines.
Ordinary monomials (powers retained); no semantic multilinear shortcut."""
from pathlib import Path
import sys,itertools
B=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(B/'C2537_C2544/R2537'),str(B/'C2009_C2016/G2012')]
import native_prefix as R
import outer as V

def add(a,b,p,ca=1,cb=1):
    z={}
    for row,c in ((a,ca),(b,cb)):
        for m,v in row.items():
            t=(z.get(m,0)+c*v)%p
            if t:z[m]=t
            else:z.pop(m,None)
    return z

def mul(a,x):return {tuple(sorted(m+(x,))):v for m,v in a.items()}
def degree(a):return max(map(len,a),default=0)
def ax(c,p):
    z={():1}
    for i in c:
        t=mul(z,abs(i)); z=add(z,t,p,1,-1) if i>0 else t
    return z

class PC:
    def __init__(self,F,n,p,d):
        self.F=F;self.n=n;self.p=p;self.d=d;self.lines=[];self.rec=[];self.basis={}
    def line(self,row,record):
        assert degree(row)<=self.d
        self.lines.append(row);self.rec.append(record)
        return len(self.lines)-1
    def lin(self,i,j,a,b):
        return self.line(add(self.lines[i],self.lines[j],self.p,a,b),('lin',i,j,a,b))
    def times(self,i,x):
        return self.line(mul(self.lines[i],x),('mul',i,x))
    def insert(self,i):
        while self.lines[i]:
            m=max(self.lines[i],key=lambda m:(len(m),m));v=self.lines[i][m]
            if m not in self.basis:
                if v!=1:i=self.lin(i,i,pow(v,-1,self.p),0)
                self.basis[m]=i
                return True, m==()
            i=self.lin(i,self.basis[m],1,-v)
        return False,False
    def run(self):
        # High-degree clause axioms cannot occur in a degree-d proof.
        for c in self.F:
            assert len(set(c))==len(c) and all(-l not in c for l in c)
            if len(c)>self.d:continue
            row=ax(c,self.p)
            assert degree(row)==len(c)
            changed,done=self.insert(self.line(row,('ax',c)))
            if done:return self.basis[()]
        if self.d>=2:
            for x in range(1,self.n+1):
                changed,done=self.insert(self.line({(x,x):1,(x,):self.p-1},('bool',x)))
                if done:return self.basis[()]
        used=set()
        while True:
            # Degree-first echelon pivots ensure low-degree basis rows span
            # exactly intersection of full span with degree <= d-1.
            batch=[(i,x) for i in self.basis.values() if degree(self.lines[i])<self.d
                   for x in range(1,self.n+1) if (i,x) not in used]
            if not batch:return None
            for i,x in batch:
                used.add((i,x))
                changed,done=self.insert(self.times(i,x))
                if done:return self.basis[()]
    def verify(self,terminal):
        old=[]
        for rec,src in zip(self.rec,self.lines):
            tag=rec[0]
            if tag=='ax':
                assert rec[1] in self.F; row=ax(rec[1],self.p)
            elif tag=='bool':
                x=rec[1]; assert 1<=x<=self.n;row={(x,x):1,(x,):self.p-1}
            elif tag=='lin':
                _,i,j,a,b=rec;assert max(i,j)<len(old);row=add(old[i],old[j],self.p,a,b)
            else:
                _,i,x=rec;assert i<len(old) and 1<=x<=self.n;row=mul(old[i],x)
            assert row==src and degree(row)<=self.d
            old.append(row)
        if terminal is not None:assert old[terminal]=={():1}
        return len(old),sum(map(len,old)),len(self.basis)

def rows(x,y,z,g):
    return [(x if not a else -x,y if not b else -y,z if g(a,b) else -z)
            for a,b in itertools.product((0,1),repeat=2)]
def raw(F):return R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in F])
# Actual gate-consistency CNF: z3=(x1 xor x2), z4=(x1 xor x2),
# o=(z3 xor z4); force o true or false. Candidate xor validation uses
# repeated independently defined gates; false branch satisfiable.
for p in (2,3):
  for o in (0,1):
    F=rows(1,2,3,lambda a,b:a^b)+rows(1,2,4,lambda a,b:a^b)+rows(3,4,5,lambda a,b:a^b)+[(5 if o else -5,)]
    F=[tuple(sorted(set(c))) for c in F]
    W=raw(F);count=0
    for vals in itertools.product((0,1),repeat=5):
        truth=all(any(vals[abs(l)-1]==int(l>0) for l in c) for c in F)
        assert V.val(W,V.mark(vals))==truth;count+=truth
    pc=PC(F,5,p,3);end=pc.run();stats=pc.verify(end)
    assert (end is not None)==(count==0)
    print('field',p,'forced output',o,'raw',len(W),'sat',count,'lines/monomials/rank',stats,'terminal',end)
