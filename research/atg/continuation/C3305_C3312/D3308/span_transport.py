"""Proof-bearing difference-automaton certificates and D3298 boundary crop.
No expansion in power j, no new rank language."""
from pathlib import Path
from itertools import product
import sys
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3297_C3304/D3298'))
from projectseq import *
from sumtrain import kron3,tensor_rows,nzletters

def xor(xs):
    v=0
    for x in xs:v^=x
    return v
def selected(bits,rows):
    return xor(row for i,row in enumerate(rows)if bits>>i&1)
def coefficients(rows,target):
    piv={}
    for i,v in enumerate(rows):
        c=1<<i
        while v:
            h=v.bit_length()-1
            if h not in piv:piv[h]=(v,c);break
            a,b=piv[h];v^=a;c^=b
    c=0
    while target:
        h=target.bit_length()-1
        if h not in piv:return None
        a,b=piv[h];target^=a;c^=b
    return c
def diff(T,d,k,tr):
    j=len(tr[0].layers);a,b,c=tr
    assert all(goodtrain(z,k,n,j)for z,n in zip(tr,d))
    ws=[a.widths[r]*b.widths[r]*c.widths[r]for r in range(j+1)]
    init=kron3(a.initial,b.initial,c.initial,b.widths[0],c.widths[0])|(1<<ws[0])
    fin=kron3(a.final,b.final,c.final,b.widths[-1],c.widths[-1])|(1<<ws[-1])
    base={ (x,y,z) for x,y,z,v in P.nz(T,d) if v}
    Mats=[]
    for r in range(j):
        acc={}
        for t in range(k):
            for aa,bb,cc in product(nzletters(a,r,t,d[0]),nzletters(b,r,t,d[1]),nzletters(c,r,t,d[2])):
                l=(aa[0],bb[0],cc[0])
                m=tensor_rows(aa[1],bb[1],cc[1],b.widths[r+1],c.widths[r+1])
                prev=acc.get(l,(0,)*ws[r]);acc[l]=tuple(x^y for x,y in zip(prev,m))
        out={}
        for l in sorted(set(acc)|base):
            m=acc.get(l,(0,)*ws[r])+(int(l in base)<<ws[r+1],)
            if any(m):out[l]=m
        Mats.append(out)
    return tuple(w+1 for w in ws),init,fin,Mats
def verify(A0,C):
    ws,init,fin,M=A0;rows,ic,cs=C
    if len(rows)!=len(ws) or len(cs)!=len(M):return False
    if any(type(b)is not int or b<0 or b.bit_length()>w for r,w in zip(rows,ws)for b in r):return False
    if type(ic)is not int or ic<0 or ic.bit_length()>len(rows[0]) or selected(ic,rows[0])!=init:return False
    for r,Ms in enumerate(M):
        if set(cs[r])!=set(Ms):return False
        for l,mat in Ms.items():
            co=cs[r][l]
            if len(co)!=len(rows[r]):return False
            for q,v in zip(co,rows[r]):
                if type(q)is not int or q<0 or q.bit_length()>len(rows[r+1]):return False
                if selected(q,rows[r+1])!=step(v,mat):return False
    return all(dot(v,fin)==0 for v in rows[-1])
def make(A0):
    ws,init,fin,M=A0;rows=[[init]]
    for r,Ms in enumerate(M):
        nxt=[];piv={}
        for mat in Ms.values():
            for v in rows[-1]:
                a=step(v,mat)
                if basis_add(piv,a):nxt.append(a)
        rows.append(nxt)
    cs=[{l:tuple(coefficients(rows[r+1],step(v,mat))for v in rows[r])for l,mat in Ms.items()}for r,Ms in enumerate(M)]
    C=(rows,1,cs)
    if not verify(A0,C):raise ValueError('not a zero-series certificate')
    return C
def choose_with_dual(T,d,k,tr,left):
    bs=[boundary_vec(tr[1],left,t,d[1])for t in range(k)]
    cs=[boundary_vec(tr[2],left,t,d[2])for t in range(k)]
    cols=[pair(b,c)for b,c in zip(bs,cs)]
    width=d[1]*d[2];slices=[sum(int(v)<<i for i,v in enumerate(T[x*width:(x+1)*width]))for x in range(d[0])]
    for t,f in sparse_duals(cols):
        x=next((x for x,s in enumerate(slices)if dot(f,s)),None)
        if x is not None:
            y,z=bs[t].index(1),cs[t].index(1)
            assert all(dot(f,v)==(i==t)for i,v in enumerate(cols))
            return t,(x,y,z),f
    raise ValueError('no dual')
def crop(T,d,k,tr,C,left):
    src=diff(T,d,k,tr)
    if not verify(src,C):raise ValueError('invalid source certificate')
    ws,init,fin,M=src;rows,ic,cs=C
    t,xyz,f=choose_with_dual(T,d,k,tr,left)
    x,y,z=xyz
    nxt=[fix_boundary(a,left,t,p)for a,p in zip(tr,xyz)]
    dst=diff(T,d,k,nxt);ws2,init2,fin2,M2=dst
    # Pair flattening order matches pair(b,c) in historical project.py.
    letters=[(x,Y,Z)for Y in range(d[1])for Z in range(d[2])if f>>(Y*d[2]+Z)&1]
    if left:
        assert ws2==ws[1:] and M2==M[1:] and fin2==fin
        assert init2==xor(step(init,M[0][l])for l in letters if l in M[0])
        # Actual composition of old membership and transition coefficients.
        # No Gaussian recomputation of any target basis.
        ic2=xor(selected(ic,cs[0][l])for l in letters if l in M[0])
        C2=(rows[1:],ic2,cs[1:])
    else:
        assert ws2==ws[:-1] and M2==M[:-1] and init2==init
        assert fin2==xor(sum(dot(row,fin)<<i for i,row in enumerate(M[-1][l]))for l in letters if l in M[-1])
        C2=(rows[:-1],ic,cs[:-1])
        # Annihilation proof from old last-step certificates, not a
        # new span search.  Each summand is a combination of old
        # terminal basis rows, all dot(fin)=0.
        for i,v in enumerate(rows[-2]):
            assert all(dot(selected(cs[-1][l][i],rows[-1]),fin)==0 for l in letters if l in M[-1])
            assert dot(v,fin2)==0
    assert verify(dst,C2)
    return nxt,C2,len(letters)
def live_control(terms,d,k,j):
    out=[]
    for h,n in enumerate(d):
        layers=[]
        for r in range(j):
            w0=1 if r==0 else 2;w1=1 if r==j-1 else 2
            layers.append({(t,x):tuple(terms[(t+i)%k][h][x]<<(0 if w1==1 else t%2)for i in range(w0))
                           for t in range(k)for x in range(n)})
        out.append(Train((1,)+(2,)*(j-1)+(1,),1,1,layers))
    return out
def reverse(z):
    ls=[]
    for r in reversed(range(len(z.layers))):
        ls.append({key:tuple(sum(((row>>i)&1)<<h for h,row in enumerate(mat))for i in range(z.widths[r+1]))for key,mat in z.layers[r].items()})
    return Train(z.widths[::-1],z.final,z.initial,ls)
if __name__=='__main__':
    R0=A.ST.compile_system([('const',0,0,None)]);d=R0.dim;terms=P.unpack(R0.witness({0:0},A.mul2),d);k=len(terms);j=5;T=R0.T
    tr=live_control(terms,d,k,j)
    tests=cells=letters=bad=0
    for left in (True,False):
        rr=tr if left else [reverse(z)for z in tr]
        src=diff(T,d,k,rr);C=make(src)
        cells+=sum(len(v)for c in C[2]for v in c.values())
        for _ in range(j-1):
            # Wrong old init coeff rejected; cannot be a proof of extraction.
            B=(C[0],C[1]^(1<<len(C[0][0])),C[2])
            assert not verify(diff(T,d,k,rr),B);bad+=1
            rr,C,l=crop(T,d,k,rr,C,left);letters+=l;tests+=1
        assert verify(diff(T,d,k,rr),C)
        fs=project_sequence(T,d,k,1,rr)[0]
        assert P.check(T,d,fs,A.mul2)
    print('actual j5 ST difference certificates both directions; initial closed coefficient cells',cells,'crop steps',tests,'dual letters',letters,'tampered coeff rejects',bad,'base CP checks',2)
    # Independent pair columns with no coordinate singleton: actual
    # boundary dual must use multiple physical pair coordinates.
    terms2=[(tuple(int(i==t)for i in range(3)),b,(1,))for t,b in enumerate([(1,1,0),(1,0,1),(1,1,1)])]
    d2=(3,3,1);k2=3;T2=tuple(xor(a[x]&b[y]&c[z]for a,b,c in terms2)for x,y,z in product(range(3),range(3),range(1)))
    multi=0
    tr2=live_control(terms2,d2,k2,3)
    for left in (True,False):
        rr=tr2 if left else [reverse(z)for z in tr2]
        C=make(diff(T2,d2,k2,rr))
        for _ in range(2):
            rr,C,l=crop(T2,d2,k2,rr,C,left);multi+=l>1
        assert P.check(T2,d2,project_sequence(T2,d2,k2,1,rr)[0],A.mul2)
    assert multi==4
    print('non-coordinate singleton dual controls',multi,'actual coefficient-composition crops',4)
