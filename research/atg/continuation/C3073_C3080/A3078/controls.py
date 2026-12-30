"""Literal raw finite-digit modular blocks; actual adaptive two-round Q controls."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2001_C2008/G2004'))
import packed_q as Q
N=Q.N

def signed_digs(x,p,n):
    d=[]
    for _ in range(n): d.append(x%p); x//=p
    assert x==0
    return d

def bits(x,n): return [(x>>i)&1 for i in range(n)]
def pa(m,tag):
    # Active place alternates with the seed; inactive has zero retained digits.
    t=m+1; loss=max(1,t//2)
    return [(p,t*(m+2) if (m+tag)%2==i else 0,loss)
              for i,p in enumerate((2,3))]
def build(m,tag):
    seq=pa(m,tag)
    tagbits=bits(tag,2); clauses=[[(i,bool(b))] for i,b in enumerate(tagbits)]
    nv=2; blocks=[]
    def alloc(n):
        nonlocal nv
        a=list(range(nv,nv+n));nv+=n;return a
    def forbid(vars,word):
        clauses.append([(var,not bool(b)) for var,b in zip(vars,word)])
    for p,q,l in seq:
        w=q+l; k=(p-1).bit_length()
        xx=[alloc(k) for _ in range(w)]; yy=[alloc(k) for _ in range(w)]
        c=alloc(w+1); clauses.append([(c[0],False)])
        for digit in range(w):
            if digit<q:
                clauses.extend([[(v,False)] for v in yy[digit]])
            variables=xx[digit]+yy[digit]+[c[digit],c[digit+1]]
            for a,b,cin,cout in product(range(2**k),range(2**k),range(2),range(2)):
                if not (a<p and b<p and a+b+cin==p*cout):
                    forbid(variables,bits(a,k)+bits(b,k)+[cin,cout])
        blocks.append((p,w,k,xx,yy,c))
    F=N.encode_formula(clauses)
    def assign(values):
        out=tagbits+[0]*(nv-2)
        for (p,w,k,xx,yy,c),(x,y) in zip(blocks,values):
            aa=signed_digs(x,p,w);bb=signed_digs(y,p,w);cin=0
            for i,(a,b) in enumerate(zip(aa,bb)):
                for var,v in zip(xx[i],bits(a,k)):out[var]=v
                for var,v in zip(yy[i],bits(b,k)):out[var]=v
                out[c[i]]=cin;cin=(a+b+cin)//p
            out[c[-1]]=cin
        return out
    vals=[]
    for p,q,l in seq:
        X=0 if tag==1 and m%2==0 else abs((5 if p==2 else 4)**m-(5 if p==2 else 4)**3)
        modulus=p**(q+l);x=pow(X,m+1,modulus);y=(-x)%modulus
        vals.append((x,y))
    expected=all(y%p**q==0 for (p,q,l),(x,y) in zip(seq,vals))
    return F,assign(vals),assign([(0,0),(0,0)]),expected,vals,seq

def pack(E,p,F,m,w,sign):
    q,tab=p
    M=N.Machine(F,5,q,lambda s,a,v:tab[N.scan_index(s,a,v)])
    H=[Q.snap(M)];M.step();H.append(Q.snap(M))
    return Q.build(E,F,H,m,w if sign else None)

hits={0:[],1:[],2:[]}; valtests=qs=0; reached=[]; nonzeroerr=0; maxraw=0
for m in range(1,7):
    rows=[build(m,tag) for tag in range(3)]
    for i,(F,W,A,ok,vs,seq) in enumerate(rows):
        maxraw=max(maxraw,len(F)); assert N.raw_verify(F,A);valtests+=1
        assert N.raw_verify(F,W)==ok;valtests+=1
        if ok:
            hits[i].append(m)
            if any(y for x,y in vs):nonzeroerr+=1
        for j,(_,W2,_,_,_,_) in enumerate(rows):
            if i!=j: assert not N.raw_verify(F,W2);valtests+=1
        bad=W[:];bad[0]^=1;assert not N.raw_verify(F,bad);valtests+=1
    # Real Q packets; use YES on even seeds to reach identity tag 1,
    # NO on odd seeds but avoid the first row's actual success.
    sign= m%2==0 or rows[0][3]
    E=N.serialize([N.Row(1 if sign else 2,(0,)*5+(1,)*6)]*N.SCAN_D,1,5)
    p=N.parse(E,5)
    F,W,A,ok,*_=rows[0];z=pack(E,p,F,m,A,sign)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(W),z,p);qs+=1
    tag=1 if z.yes else 2;reached.append((m,tag))
    F,W,A,ok,*_=rows[tag];z2=pack(E,p,F,m,A,sign)
    assert Q.check_q(E,Q.mark(F),Q.mark([1]*m),Q.mark(W),z2,p)==(sign or not ok);qs+=1
print('actual two-prime tagged modular Val',valtests,'physical Q',qs,
      'max raw bits',maxraw,'hits',hits,'nonzero-error hits',nonzeroerr,'branches',reached)
