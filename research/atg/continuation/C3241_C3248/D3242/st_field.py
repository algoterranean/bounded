"""Schaefer–Stefankovic quadratic→minrank→CP reduction in arbitrary fixed finite field (signed tensor coefficients).
No external dependencies. Actual dense signed coordinates stored as tuples for
memory, row-major (row,column,slice); CP factor tuples group row, col, slice
vectors per term, same order as ROOT3063.dims_eq.
"""
from dataclasses import dataclass

def eval_eq(eq, s, fld):
    mul=fld.mul;add=fld.add
    op,w,u,v=eq
    if op=='add':return s[w]==add(s[u],s[v])
    if op=='mul':return s[w]==mul(s[u],s[v])
    if op=='eq':return s[w]==s[u]
    if op=='const':return s[w]==u
    raise ValueError(op)

def normalize(eqs,fld):
    eqs=tuple(eqs)
    names=set()
    for op,w,u,v in eqs:
        if not isinstance(w,int) or w<0:raise ValueError('bad variable')
        ns=(w,) if op=='const' else (w,u) if op=='eq' else (w,u,v) if op in ('add','mul') else ()
        if not ns or any(not isinstance(x,int) or x<0 for x in ns):raise ValueError('bad equation')
        if op=='const' and (type(u)is not int or not 0<=u<fld.q or v is not None):raise ValueError('bad constant')
        if op=='eq' and v is not None:raise ValueError('bad equality')
        names.update(ns)
    central={x:i for i,x in enumerate(sorted(names))}
    copies={};out=[]
    for op,w,u,v in eqs:
        actual=[]
        for source in ((w,) if op=='const' else (w,u) if op=='eq' else (w,u,v)):
            fresh=len(central)+len(copies);copies[fresh]=source;actual.append(fresh)
        if op=='const':out.append((op,actual[0],u,None))
        elif op=='eq':out.append((op,*actual,None))
        else:out.append((op,*actual))
        out.extend(('eq',a,central[copies[a]],None)for a in actual)
    # If system empty add fresh tautological allowed eq 0=0 via copy
    # caller generally supplies nonempty; reject to retain positive size.
    if not out:raise ValueError('empty equation system')
    return central,copies,tuple(out)

@dataclass
class Reduction:
    dim:tuple
    k:int
    T:tuple
    normalized:tuple
    central:dict
    copies:dict
    # matrices: rank-one derivative rows/cols supports, then constant.
    # Binary derivatives represented as explicit (rowset,colset) factors.
    matrices:tuple
    constants:tuple
    auxiliaries:tuple
    blocks:tuple
    @property
    def threshold(self):return self.k

    def assignment(self,sigma,fld):
        s={v:sigma[x]for x,v in self.central.items()}
        s.update({v:sigma[x]for v,x in self.copies.items()})
        if not all(eval_eq(e,s,fld)for e in self.normalized):raise ValueError('not a solution')
        for i,source in self.auxiliaries:s[i]=fld.neg(s[source])
        return s

    def witness(self,sigma,fld):
        mul=fld.mul;add=fld.add
        s=self.assignment(sigma,fld)
        a,b,c=self.dim;terms=[]
        # Each A_x derivative slice is an explicit rank-one 0-1 matrix.
        # T=(A1+sum s[x]Ax)⊗econst + sum Ax⊗(ex+s[x]econst).
        for x,(rs,cs) in enumerate(self.matrices):
            z=[0]*c;z[x]=1;z[-1]=fld.neg(s[x])
            terms.extend(int(i in rs)for i in range(a))
            terms.extend(int(j in cs)for j in range(b))
            terms.extend(z)
        # Valid choice makes off-diagonal matrix entries vanish.
        # Each 3x3 block upper left 2x2 is identity and last col
        # equals B13 col1 + B23 col2. Two rank-one factors exact.
        for ell,B in enumerate(self.blocks):
            # variable entries encoded as ('v',idx)
            M=[[s[v[1]] if isinstance(v,tuple) else v for v in row]for row in B]
            for i in range(3):
                assert M[i][2]==add(mul(M[i][0],M[0][2]),mul(M[i][1],M[1][2]))
            for t in range(2):
                x=[0]*a;y=[0]*b;z=[0]*c
                for i in range(3):x[3*ell+i]=M[i][t]
                y[3*ell+t]=1;y[3*ell+2]=M[t][2];z[-1]=1
                terms.extend(x);terms.extend(y);terms.extend(z)
        assert len(terms)==self.k*(a+b+c)
        return tuple(terms)

    def check_witness(self,w,fld):
        mul=fld.mul;add=fld.add
        a,b,c=self.dim;L=a+b+c
        if len(w)!=self.k*L or any(type(x)is not int or not 0<=x<fld.q for x in w):return False
        # Sparse accumulation of the *actual* CP factors; no hidden
        # reliance on matrix reduction proof or on expected witness.
        z={}
        for l in range(self.k):
            x=w[l*L:(l+1)*L];I=[(i,s)for i,s in enumerate(x[:a])if s]
            J=[(j,s)for j,s in enumerate(x[a:a+b])if s]
            H=[(h,s)for h,s in enumerate(x[a+b:])if s]
            for i,u in I:
                for j,v in J:
                    q=mul(u,v)
                    for h,t in H:
                        p=(i*b+j)*c+h;z[p]=add(z.get(p,0),mul(q,t))
        return all(v==self.T[p]for p,v in z.items()) and sum(v!=0 for v in z.values())==sum(x!=0 for x in self.T)

def compile_system(eqs,fld):
    central,copies,E=normalize(eqs,fld)
    nv=len(central)+len(copies)
    V=lambda i:('v',i)
    blocks=[];occ=[[]for _ in range(nv)]
    for l,(op,w,u,v) in enumerate(E):
        if op=='add':B=((1,0,V(u)),(0,1,V(v)),(1,1,V(w)))
        elif op=='mul':B=((1,0,V(w)),(0,1,V(u)),(fld.neg(1),V(v),0))
        elif op=='eq':B=((1,0,V(u)),(0,1,0),(1,1,V(w)))
        elif op=='const':B=((1,0,u),(0,1,0),(1,1,V(w)))
        else:raise ValueError(op)
        blocks.append(B)
        for i,row in enumerate(B):
            for j,z in enumerate(row):
                if isinstance(z,tuple):occ[z[1]].append((3*l+i,3*l+j))
    N=3*len(E);matrices=[];aux=[]
    C=[0]*(N*N)
    for l,B in enumerate(blocks):
        for i,row in enumerate(B):
            for j,z in enumerate(row):
                if not isinstance(z,tuple):C[(3*l+i)*N+3*l+j]=z
    for v,ss in enumerate(occ):
        rs=[r for r,c in ss];cs=[c for r,c in ss]
        assert ss and len(set(rs))==len(rs) and len(set(cs))==len(cs)
        assert all(r%3==2 for r in rs) or all(c%3==2 for c in cs)
        matrices.append((frozenset(rs),frozenset(cs)))
        if len(ss)>1:
            for r,c in ss:
                aux.append((v,r,frozenset(j for j in cs if j!=c)))
    # Original variables first; each extra u_j derivative single row.
    auxiliaries=[]
    for source,r,cs in aux:
        auxiliaries.append((len(matrices),source))
        matrices.append((frozenset([r]),cs))
    c=len(matrices)+1;T=bytearray(N*N*c) if fld.q<=256 else [0]*(N*N*c)
    # Populate sparse derivative rectangles and constants directly.
    for x,(rs,cs)in enumerate(matrices):
        for i in rs:
            for j in cs:T[(i*N+j)*c+x]=1
    for p,x in enumerate(C):
        if x:T[p*c+c-1]=x
    return Reduction((N,N,c),2*len(E)+len(matrices),(bytes(T) if fld.q<=256 else tuple(T)),E,central,copies,
                     tuple(matrices),tuple(C),tuple(auxiliaries),tuple(blocks))

def extract_solution(R,w,fld):
    """Actual reverse field solver from a checked CP rank witness.
    Extend independent derivative slices greedily by actual rank-one
    matrices of supplied w, solve constant slice coordinates. Arithmetic
    uses supplied finite field operations. Returns original
    variable values, or raises ValueError on an invalid candidate."""
    mul=fld.mul;inv=fld.inv;add=fld.add;sub=fld.sub
    if not R.check_witness(w,fld):raise ValueError('invalid CP witness')
    n,b,c=R.dim;L=n+b+c
    piv={}
    def reduce(v):
        v=list(v);out={}
        for p,(q,co) in sorted(piv.items()):
            a=v[p]
            if a:
                for i,u in enumerate(q):v[i]=sub(v[i],mul(a,u))
                for i,u in co.items():out[i]=add(out.get(i,0),mul(a,u))
        return v,out
    def push(v,id):
        v,co=reduce(v)
        p=next((i for i,x in enumerate(v)if x),None)
        if p is None:return False
        a=inv(v[p]);co={i:fld.neg(x)for i,x in co.items()};co[id]=1
        piv[p]=([mul(a,x)for x in v],{i:mul(a,x)for i,x in co.items()if x})
        return True
    d=len(R.matrices)
    for i,(rs,cs)in enumerate(R.matrices):
        a=[int(x in rs and y in cs)for x in range(n)for y in range(b)]
        if not push(a,i):raise ValueError('derivative not independent')
    for j in range(R.k):
        a=w[j*L:(j+1)*L]
        push([mul(x,y)for x in a[:n]for y in a[n:n+b]],d+j)
    if len(piv)>R.k:raise ValueError('span exceeds paid rank')
    v,co=reduce(R.constants)
    if any(v):raise ValueError('constant slice missing')
    s={i:fld.neg(co.get(i,0))for i in range(d)}
    if not all(eval_eq(e,s,fld)for e in R.normalized):raise ValueError('internal equation failure')
    return {x:s[i]for x,i in R.central.items()}

def parse_raw(raw):
    """Exact historical 3-bit token CNF grammar, including empty clauses."""
    if len(raw)%3 or any(v not in (0,1)for v in raw):raise ValueError('bad raw')
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2]for i in range(0,len(raw),3)]
    i=0;F=[];mx=-1
    while i<len(ts):
        if ts[i]!=0:raise ValueError('not clause open')
        i+=1;C=[]
        while i<len(ts)and ts[i]!=1:
            if ts[i]not in (2,3):raise ValueError('not literal sign')
            p=ts[i]==2;i+=1;r=i
            while i<len(ts)and ts[i]==4:i+=1
            if i==r or i>=len(ts)or ts[i]!=5:raise ValueError('bad unary name')
            v=i-r-1;mx=max(mx,v);C.append((v,p));i+=1
        if i>=len(ts):raise ValueError('missing clause close')
        i+=1;F.append(tuple(C))
    return mx+1,tuple(F)

def closure_system(raw,fld):
    """Actual raw SAT→quadratic system whose any-field solutions have
    Boolean original variables, with explicit evaluated aux lift.
    Returns (reduction, original-to-system lift, number of input bits)."""
    n,F=parse_raw(raw);E=[('mul',i,i,i)for i in range(n)]
    # fixed constants 0 and1; gate plan for auxiliary values
    zero=n;one=n+1;nextid=n+2;E.extend([('const',zero,0,None),('const',one,1,None)])
    plan=[]
    def gate(op,a,b):
        nonlocal nextid
        w=nextid;nextid+=1;E.append((op,w,a,b));plan.append((op,w,a,b));return w
    for C in F:
        prod=one
        for i,p in C:
            if p:
                z=nextid;nextid+=1;E.append(('add',one,i,z));plan.append(('not',z,i,None))
            else:z=i
            prod=gate('mul',prod,z)
        E.append(('eq',prod,zero,None))
    def lift(bits,fld):
        if len(bits)!=n or any(v not in (0,1)for v in bits):raise ValueError('bad SAT bits')
        s={i:v for i,v in enumerate(bits)};s[zero]=0;s[one]=1
        for op,w,a,b in plan:s[w]=fld.sub(1,s[a])if op=='not' else fld.mul(s[a],s[b])
        return s
    return compile_system(E,fld),lift,n
