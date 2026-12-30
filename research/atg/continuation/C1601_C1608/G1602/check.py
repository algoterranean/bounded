from itertools import product
from pathlib import Path
from random import Random
import importlib.util,sys
rng=Random(1602)
def W(n):return list(product((0,1),repeat=n))
def xor(a,b):return tuple(x^y for x,y in zip(a,b))
def dot(a,b):return sum(x*y for x,y in zip(a,b))%2
def mv(A,y):return tuple(dot(a,y) for a in A)
def basis(rows):
    B={}
    for a in rows:
        v=tuple(a)
        for j,b in sorted(B.items()):
            if v[j]:v=xor(v,b)
        if any(v):B[next(j for j,b in enumerate(v) if b)]=v
    return [b for j,b in sorted(B.items())]
def gauss(A,b,n):
    R=[list(a)+[d] for a,d in zip(A,b)];r=0;pivot=[]
    for j in range(n):
        k=next((k for k in range(r,len(R)) if R[k][j]),None)
        if k is None:continue
        R[r],R[k]=R[k],R[r]
        for k in range(len(R)):
            if k!=r and R[k][j]:R[k]=list(xor(R[k],R[r]))
        pivot.append(j);r+=1
    if any(not any(a[:-1]) and a[-1] for a in R):return None
    free=[j for j in range(n) if j not in pivot]
    y0=[0]*n
    for i,j in enumerate(pivot):y0[j]=R[i][-1]
    cols=[]
    for k in free:
        u=[0]*n;u[k]=1
        for i,j in enumerate(pivot):u[j]=R[i][k]
        cols.append(u)
    return tuple(y0),list(zip(*cols)) if cols else [() for _ in range(n)],len(free)
# actual raw Val verifier
HERE=Path(__file__).resolve().parent
path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",path)
Nw=importlib.util.module_from_spec(spec);sys.modules[spec.name]=Nw;spec.loader.exec_module(Nw)
gatechecks=charts=rawcontrols=valid=preproj=0
for _ in range(160):
    n=6;s=7;N=n+s+1 # final coordinate constant
    # fixed number of possible AND gates; actual gate list genuine.
    gates=[];forms=[];pairs=[]
    for j in range(n):
        forms.append(tuple(int(i==j) for i in range(N)))
    forms += [tuple(0 for i in range(N)),tuple(int(i==N-1) for i in range(N))]
    for j in range(s):
        # arbitrary affine intermediate wired via XOR, plus AND
        a,b=rng.sample(range(len(forms)),2);gates.append(('xor',a,b));forms.append(xor(forms[a],forms[b]))
        a,b=rng.sample(range(len(forms)),2);gates.append(('and',a,b));pairs.append((forms[a],forms[b]))
        forms.append(tuple(int(i==n+j) for i in range(N)))
    def evaluate(y):
        v=list(y)+[0,1]
        for op,a,b in gates:v.append(v[a]^v[b] if op=='xor' else v[a]&v[b])
        return v
    L=basis([u[:n] for a,b in pairs for u in (a,b)])
    r=len(L)
    # choose arbitrary source output-bit constraints (simulated exact raw key/marker bits)
    keyidx=rng.sample(range(len(forms)),3)
    keytrue=rng.choice(W(3));wi=rng.sample(range(len(forms)),3)
    F=[tuple((rng.randrange(3),rng.randrange(2)) for _ in range(rng.randrange(1,4))) for _ in range(rng.randrange(4))]
    F.append(((2,0),(2,1)));rawF=Nw.encode_formula(F)
    # equality projection from annihilator of z matrix
    Ay=[forms[i][:n] for i in keyidx];Az=[forms[i][n:-1] for i in keyidx];d=xor(keytrue,tuple(forms[i][-1] for i in keyidx))
    J=[a for a in W(len(Az)) if not any(mv(list(zip(*Az)),a))]
    JM=[tuple(dot(a,col) for col in zip(*Ay)) for a in J];Jd=mv(J,d)
    for y in W(n):
        ev=evaluate(y)
        if tuple(ev[i] for i in keyidx)==keytrue:assert mv(JM,y)==Jd;preproj+=1
    found=set();found_valid=set()
    # t map can computed by linear coordinate solution; tiny test enumerate one representative.
    for t in W(r):
        sol=gauss(L,t,n);assert sol is not None
        x=sol[0];z=[]
        for a,b in pairs:
            full=x+tuple(z)+tuple(0 for _ in range(s-len(z)))+(1,)
            z.append(dot(a,full)&dot(b,full))
        z=tuple(z)
        for y in W(n):
            if mv(L,y)!=t:continue
            full=y+z+(1,);ev=evaluate(y)
            assert tuple(dot(a,full) for a in forms)==tuple(ev);gatechecks+=1
        rhs=xor(d,mv(Az,z));sol=gauss(L+Ay,t+rhs,n)
        if sol is None:continue
        charts+=1
        y0,U,k=sol
        for seed in W(k):
            y=xor(y0,mv(U,seed));ev=evaluate(y)
            assert tuple(ev[i] for i in keyidx)==keytrue
            w=tuple(dot(forms[i],y+z+(1,)) for i in wi)
            assert w==tuple(ev[i] for i in wi)
            found.add((y,w));rawcontrols+=1
            if Nw.raw_verify(rawF,w):found_valid.add((y,w));valid+=1
    expected={(y,tuple(ev[i] for i in wi)) for y in W(n) if tuple((ev:=evaluate(y))[i] for i in keyidx)==keytrue}
    assert found==expected and found_valid=={(y,w) for y,w in expected if Nw.raw_verify(rawF,w)}
print(f"exact source quotient gate outputs {gatechecks}; compatible affine charts {charts}; genuine raw candidate controls {rawcontrols}, valid {valid}; necessary output projection {preproj}")
