"""One-false-equation Schaefer–Stefankovic exact CP near-solution, and
fixed diagonal proof restriction on the original three-mode equations."""
from pathlib import Path
from dataclasses import replace
from itertools import product
import sys
B=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(B/'C3137_C3144/Z3139'))
from st_tensor import compile_system,eval_eq

def mul(a,b,f):
    r=0
    while b:
        if b&1:r^=a
        a<<=1;b>>=1
    while r.bit_length()>=f.bit_length():r^=f<<(r.bit_length()-f.bit_length())
    return r
F={1:3,2:7,3:11,4:19,5:37,6:67}
# h=(t²+t+1)(t³+t+1). Single final equation h=0.
E=[('const',1,0,None),('const',2,1,None)]
def gate(op,a,b):
    j=max(x[1] for x in E)+1;E.append((op,j,a,b));return j
t2=gate('mul',0,0);t3=gate('mul',t2,0)
a=gate('add',gate('add',t2,0),2);b=gate('add',gate('add',t3,0),2)
h=gate('mul',a,b);E.append(('eq',h,1,None))
R=compile_system(E)
def eval_dag(t,m):
    s={0:t}
    for op,w,u,v in E[:-1]:
        s[w]=u if op=='const' else s[u]^s[v] if op=='add' else m(s[u],s[v])
    return s

def near_witness(R,sigma,m):
    s={v:sigma[x]for x,v in R.central.items()}
    s.update({v:sigma[x]for v,x in R.copies.items()})
    for i,source in R.auxiliaries:s[i]=s[source]
    a,b,c=R.dim;terms=[];fails=0
    for x,(rs,cs) in enumerate(R.matrices):
        z=[0]*c;z[x]=1;z[-1]=s[x]
        terms.extend(int(i in rs)for i in range(a))
        terms.extend(int(j in cs)for j in range(b));terms.extend(z)
    for ell,B in enumerate(R.blocks):
        M=[[s[z[1]] if isinstance(z,tuple)else z for z in row]for row in B]
        err=[M[i][2]^m(M[i][0],M[0][2])^m(M[i][1],M[1][2]) for i in range(3)]
        assert err[:2]==[0,0]
        for t in range(2):
            x=[0]*a;y=[0]*b;z=[0]*c
            for i in range(3):x[3*ell+i]=M[i][t]
            y[3*ell+t]=1;y[3*ell+2]=M[t][2];z[-1]=1
            terms.extend(x);terms.extend(y);terms.extend(z)
        if err[2]:
            fails+=1;x=[0]*a;y=[0]*b;z=[0]*c
            x[3*ell+2]=err[2];y[3*ell+2]=1;z[-1]=1
            terms.extend(x);terms.extend(y);terms.extend(z)
    assert fails==sum(not eval_eq(e,s,m)for e in R.normalized)
    assert len(terms)==(R.k+fails)*sum(R.dim)
    assert replace(R,k=R.k+fails).check_witness(terms,m)
    return tuple(terms),fails

roots={};pos={}
for e,f in F.items():
    m=lambda a,b:mul(a,b,f)
    roots[e]=[t for t in range(1<<e)if eval_dag(t,m)[h]==0]
    w,err=near_witness(R,eval_dag(0,m),m);assert err==1
    if roots[e]:
        wp,err=near_witness(R,eval_dag(roots[e][0],m),m);assert err==0
        assert R.check_witness(wp,m);pos[e]=wp
    if e==1:binary=w
assert list(map(len,roots.values()))==[0,2,3,2,0,5]
print('core',R.dim,'threshold',R.k,'actual dense bits',len(R.T),'root counts',[len(x)for x in roots.values()],'exact near witness checked six fields')

def split(d,w,r):
    a,b,c=R.dim;dims=(d+a,d+b,d+c);v=[]
    A,B,C=dims
    T=bytearray(A*B*C)
    for i in range(d):T[(i*B+i)*C+i]=1
    for i,j,z in product(range(a),range(b),range(c)):
        if R.T[(i*b+j)*c+z]:T[((i+d)*B+j+d)*C+z+d]=1
    for i in range(d):
        for n in dims:v.extend(int(j==i)for j in range(n))
    for l in range(r):
        off=l*(a+b+c)
        for n in R.dim:v.extend([0]*d+list(w[off:off+n]));off+=n
    return dims,bytes(T),tuple(v)

def actual_cp_support(dims,v,r,m):
    a,b,c=dims;L=sum(dims);S={}
    for l in range(r):
        w=v[l*L:(l+1)*L]
        for (i,x),(j,y),(z,u) in product(*[[(i,x)for i,x in enumerate(w[o:o+n])if x] for o,n in ((0,a),(a,b),(a+b,c))]):
            k=(i*b+j)*c+z;S[k]=S.get(k,0)^m(m(x,y),u)
    return {k:v for k,v in S.items()if v}

# Literal restricted coordinate residuals, polynomial represented as
# dictionary of nonzero monomials per coordinate; no sampled points.
# First d-1 slots retain independent diagonal variables, then fixed
# k0+1 binary core factors. Every other declared variable is fixed zero.
def restriction(d,dims,T):
    a,b,c=dims;k=d+R.k;L=sum(dims)
    V={};mp={};nvar=0
    for l in range(k):
        off=0;co=0
        for size,n in zip(dims,R.dim):
            for j in range(size):
                idx=l*L+off+j
                if l<d-1 and j<d:
                    mp[idx]=(nvar,);nvar+=1
                elif l>=d-1 and j>=d:
                    mp[idx]=binary[(l-d+1)*sum(R.dim)+co+j-d]
                else:mp[idx]=0
            off+=size;co+=n
    def toggle(coord,mon):
        q=V.setdefault(coord,set())
        if mon in q:q.remove(mon)
        else:q.add(mon)
    for p,t in enumerate(T):
        if t:toggle(p,())
    for l in range(k):
        S=[[(i,mp[l*L+o+i])for i in range(n)if mp[l*L+o+i]!=0] for o,n in ((0,a),(a,b),(a+b,c))]
        for (i,x),(j,y),(z,u) in product(*S):
            mon=tuple(sorted(v[0] for v in (x,y,u)if isinstance(v,tuple)))
            toggle((i*b+j)*c+z,mon)
    actual={p:x for p,x in V.items()if x};expected={}
    for i,j,z in product(range(d),repeat=3):
        q={ (l*3*d+i,l*3*d+d+j,l*3*d+2*d+z) for l in range(d-1)}
        if i==j==z:q.add(())
        if q:expected[(i*b+j)*c+z]=q
    assert actual==expected and nvar==3*d*(d-1)
    # Exact Boolean x²+x restricts to itself or 0 in F2; complement
    # x+barx+1 and x*barx likewise preserve the native retained pairs.
    def poly(terms):
        q=set()
        for term in terms:
            if 0 in term:continue
            mon=tuple(sorted(y[0] for y in term if isinstance(y,tuple)))
            if mon in q:q.remove(mon)
            else:q.add(mon)
        return q
    for x in mp.values():
        bar=(nvar+x[0],)if isinstance(x,tuple) else 1-x
        assert poly([(x,x),(x,)])==({(x[0],x[0]),(x[0],)} if isinstance(x,tuple)else set())
        assert poly([(x,),(bar,),(1,)])==({(x[0],),(bar[0],),()} if isinstance(x,tuple)else set())
        assert poly([(x,bar)])==({(x[0],bar[0])} if isinstance(x,tuple)else set())
    return len(T),len(mp),len(actual)

total=0;mx=0;checks=0
for d in [2,3,5,8]:
    dims,T,v=split(d,pos[2],R.k);k=d+R.k
    for e in (2,3):
        if e==3:_,_,v=split(d,pos[e],R.k)
        m=lambda a,b:mul(a,b,F[e])
        S=actual_cp_support(dims,v,k,m);assert len(S)==sum(T)and all(T[p]==x for p,x in S.items())
        bits=bytes((x>>i)&1 for x in v for i in range(e))+b'\x01'
        assert len(bits)==e*k*sum(dims)+1 and bits[-1]==1
        decoded=tuple(sum(bits[i+j]<<j for j in range(e))for i in range(0,len(bits)-1,e))
        assert decoded==v
        mx=max(mx,len(bits));checks+=1
    q=restriction(d,dims,T);total+=q[0]+q[1]
    print('d',d,'dims',dims,'k',k,'coordinate/Boolean residuals',q[:2],'nonzero restricted coords',q[2])
print('exact all-coordinate sparse support check count',total,'extension packets',checks,'max paid bits',mx)
