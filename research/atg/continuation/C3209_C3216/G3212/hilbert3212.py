"""Explicit simultaneous linear-placeholder coefficient transport, field arbitrary."""
from pathlib import Path
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3201_C3208'/'G3204'))
from depth3204 import *

def equations_wide(C,T,n,k):
    X=C.X;nv=3*n*k
    out=[]
    for i,j,h in product(range(n),repeat=3):
        out.append(C.sub(C.const[T[(i*n+j)*n+h]],C.sum(
            C.prod([X[3*n*l+i],X[3*n*l+n+j],X[3*n*l+2*n+h]])for l in range(k))))
    out.extend(C.sub(C.power(a,C.p),a)for a in X[:nv])
    return out

def linearize(G,out,T,n,k,p):
    """Shared forward two lanes and reverse finite-difference adjoints.
       Returned gates have ONLY original X inputs; one output per original axiom."""
    nv=3*n*k;m=n**3+nv;C=Wide(nv,p);eq=equations_wide(C,T,n,k)
    A=[];B=[]
    for op,a in G:
        if op==0:u=v=C.const[a[0]]
        elif op==1:
            i=a[0]
            if i<nv:u=v=C.X[i]
            else:u,v=eq[i-nv],C.z
        else:
            f=C.sum if op==2 else C.prod
            u=f(A[j]for j in a);v=f(B[j]for j in a)
        A.append(u);B.append(v)
    incoming=[[]for _ in G];incoming[out].append(C.o)
    coeff=[[]for _ in range(m)]
    for j in range(out,-1,-1):
        if not incoming[j]:continue
        alpha=C.sum(incoming[j]);op,a=G[j]
        if alpha==C.z:continue
        if op==1 and a[0]>=nv:coeff[a[0]-nv].append(alpha)
        elif op==2:
            for t in a:incoming[t].append(alpha)
        elif op==3:
            # Every occurrence paid separately, including repeated references.
            for i,t in enumerate(a):
                weight=C.prod((alpha,*(A[h]for h in a[:i]),*(B[h]for h in a[i+1:])))
                if weight!=C.z:incoming[t].append(weight)
    return C,[C.sum(q)for q in coeff],A[out],B[out]

def prune_coeff(C,coeff,nv):
    live=set(coeff);todo=list(live)
    while todo:
        j=todo.pop();op,a=C.G[j]
        if op>=2:
            for t in a:
                if t not in live:live.add(t);todo.append(t)
    D=Wide(nv,C.p);v={}
    for j in sorted(live):
        op,a=C.G[j]
        if op==0:u=D.const[a[0]]
        elif op==1:u=D.X[a[0]]
        else:u=(D.sum if op==2 else D.prod)(v[t]for t in a)
        v[j]=u
    return D,[v[j]for j in coeff]

def assemble(C,coeff,nv):
    """Structural coefficient tuple to the actual prior wide full IPS."""
    D=Wide(nv+len(coeff),C.p);v=[]
    for op,a in C.G:
        if op==0:u=D.const[a[0]]
        elif op==1:
            if a[0]>=nv:raise ValueError('not X-only')
            u=D.X[a[0]]
        else:u=(D.sum if op==2 else D.prod)(v[j]for j in a)
        v.append(u)
    return D,D.sum(D.mul(v[j],D.X[nv+i])for i,j in enumerate(coeff))

def pack_hilbert(C,coeff,f):
    L=list(gamma(C.p))+list(gamma(len(C.G)))
    for op,a in C.G:
        L+=gamma(op)
        if op<2:L+=gamma(a[0])
        else:
            L+=gamma(len(a))
            for j in a:L+=gamma(j)
    L+=gamma(len(coeff))
    for j in coeff:L+=gamma(j)
    L+=gamma(len(f)-1);L+=encode_digits(f,C.p);L.append(1)
    return bytes(L)

def lower_hilbert(pkt,nv,m,p,n,depth_cap):
    """Physically pays all coefficient indices and all gate wires; X-only enforced."""
    if not 2<=p<=n or not prime(p) or not pkt or pkt[-1]!=1 or any(x not in (0,1)for x in pkt):return None
    i=0;end=len(pkt)-1
    def nat():
        nonlocal i
        z=0
        while i<end and pkt[i]==0:i+=1;z+=1
        if i+z>=end:raise ValueError
        a=0
        for b in pkt[i:i+z+1]:a=2*a+b
        i+=z+1;return a-1
    try:
        if nat()!=p:return None
        g=nat()
        if not 1<=g<=end-i:return None
        G=[];ds=[]
        for j in range(g):
            op=nat()
            if op<2:
                a=nat()
                if a>=(p if op==0 else nv):return None
                G.append((op,(a,)));ds.append(0)
            elif op in (2,3):
                l=nat()
                if not 2<=l<=end-i:return None
                a=tuple(nat()for _ in range(l))
                if any(t>=j for t in a):return None
                G.append((op,a));ds.append(1+max(ds[t]for t in a))
                if ds[-1]>depth_cap:return None
            else:return None
        if nat()!=m or not 1<=m<=end-i:return None
        coeff=[nat()for _ in range(m)]
        if any(t>=g for t in coeff):return None
        d=nat()
        if d<1 or (d+1)*wd(p)!=end-i:return None
        f=decode_digits(pkt[i:end],p)
        if f is None or not irr(f,p):return None
        C=Wide.__new__(Wide);C.G=G;C.p=p
        D,out=assemble(C,coeff,nv)
        if D.depths[out]>depth_cap:return None
        wide=pack_wide(D,out,f)
        return lower_wide(wide,nv+m,p,n,depth_cap)
    except ValueError:return None

def hilbert_evalids_paid(Twire,n,Pwire,Kwire,pkt,point,depth_cap):
    z=instance_paid(Twire,n,Pwire,Kwire)
    if z is None:return False
    T,p,k=z;nv=3*n*k;raw=lower_hilbert(pkt,nv,n**3+nv,p,n,depth_cap)
    return raw is not None and evalids_paid(Twire,n,Pwire,Kwire,raw,point)

def compile_hilbert(T,n,k,p,A,B,meta=None):
    oldmeta={};old=compile_depth(T,n,k,p,A,B,oldmeta)
    if old is None:return None
    _,G,out=old;nv=3*n*k;m=n**3+nv
    C,coeff,_,_=linearize(G.G,out,T,n,k,p)
    C,coeff=prune_coeff(C,coeff,nv)
    D,root=assemble(C,coeff,nv);raw=choose(D.lower(root).G,nv+m,p,n)
    binary,f,deg=parse(raw,nv+m,p,n);pkt=pack_hilbert(C,coeff,f)
    if meta is not None:meta.update(old_depth=oldmeta['wide_depth'],coeff_nodes=len(C.G),
        coeff_wires=C.wire_count(),coeff_depth=max(C.depths[j]for j in coeff),
        wide_depth=D.depths[root],wide_gates=len(D.G),wide_wires=D.wire_count(),
        degree=deg,field=len(f)-1,nonzero_syntax=sum(j!=C.z for j in coeff),
        binary_gates=len(binary),bits=len(pkt))
    return pkt,raw,C,coeff
