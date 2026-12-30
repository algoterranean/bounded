"""Actual full IPS circuit for square rank-k systems with identity slice
combination and second slice not Boolean-idempotent. Fixed char2 field.
"""
from pathlib import Path
from itertools import product
import contextlib,io
base=Path(__file__).resolve().parents[2]
prior=base/'C3129_C3136/ROOT3135/controls.py'
with contextlib.redirect_stdout(io.StringIO()):
    env={'__file__':str(prior)}
    exec(compile(prior.read_text().split('def pad(')[0],str(prior),'exec'),env)
R=env['R'];P=env['P'];DAG=env['DAG'];parse_packet=env['parse_packet'];choose_field=env['choose_field']

def compile_ips(T,d,k,aslices,bslice,i,j=None):
    """A=sum given third slices must be I; (B²+B)_ij must equal1,
    where B is given second slice. Input and k already physically paid."""
    if j is None:j=i
    if len(d)!=3 or any(x!=k for x in d) or k<1 or len(T)!=k**3 or any(v not in (0,1) for v in T):return None
    if not aslices or len(aslices)!=len(set(aslices)) or any(not 0<=h<k for h in aslices) or not all(0<=h<k for h in (bslice,i,j)):return None
    def ti(a,b,h):return (a*k+b)*k+h
    A=[[sum(T[ti(a,b,h)] for h in aslices)&1 for b in range(k)]for a in range(k)]
    B=[[T[ti(a,b,bslice)] for b in range(k)]for a in range(k)]
    if any(A[a][b]!=int(a==b) for a,b in product(range(k),repeat=2)):return None
    if ((sum(B[i][l]*B[l][j] for l in range(k))&1)^B[i][j])!=1:return None
    n=3*k*k;N=k**3;C=DAG(2*n+N);X=C.X;Y=X[n:n+N];Z=X[n+N:]
    U=[[X[3*k*l+a] for l in range(k)]for a in range(k)]
    V=[[X[3*k*l+k+b] for b in range(k)]for l in range(k)]
    t=[C.sum(X[3*k*l+2*k+h] for h in aslices)for l in range(k)]
    e=[X[3*k*l+2*k+bslice]for l in range(k)]
    tz=[C.sum(Z[3*k*l+2*k+h] for h in aslices)for l in range(k)]
    ez=[Z[3*k*l+2*k+bslice]for l in range(k)]
    def mat(ds):
        return [[C.sum(C.mul(C.mul(U[a][l],ds[l]),V[l][b]) for l in range(k))for b in range(k)]for a in range(k)]
    At=mat(t);Bt=mat(e)
    A1=[[C.add(At[a][b],C.sum(Y[ti(a,b,h)]for h in aslices))for b in range(k)]for a in range(k)]
    B1=[[C.add(Bt[a][b],Y[ti(a,b,bslice)])for b in range(k)]for a in range(k)]
    def big(A,B):
        det=C.det(A)
        # (B adj(A) B)_ij = bordered det [A B[:,j]; B[i,:] 0]
        border=[row+[B[a][j]] for a,row in enumerate(A)]+[B[i][:]+[C.z]]
        f=C.add(C.det(border),C.mul(det,B[i][j]))
        return C.mul(det,f),det
    g1,_=big(A1,B1);g0,detAt=big(At,Bt)
    K=C.mul(C.det(U),C.det(V))
    def prod(xs):
        z=C.o
        for x in xs:z=C.mul(z,x)
        return z
    corr=[]
    for l in range(k):
        rl=prod(t[h] for h in range(k) if h!=l)
        H=prod((K,U[i][l],V[l][j],rl))
        corr.append(prod((detAt,H,ez[l])))
        corr.append(prod((H,e[l],K,rl,tz[l])))
    C.add(C.add(g1,g0),C.sum(corr))
    pkt=choose_field(C.G)
    assert parse_packet(pkt,d,k)
    return pkt
