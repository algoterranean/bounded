"""Planted binary kernel -> explicit normalized rank-one matrix -> CNF.
All residues are represented by exactly-one Boolean cells. This is a direct
compile of the C1094/C1097 equations, not a SAT oracle. For raw native
encoding use the unchanged C1130 encode_formula."""
import random

def plant(q,n,m,r):
    z=[r.randrange(2) for _ in range(m)]
    if not any(z):z[0]=1
    j=z.index(1)
    A=[]
    for _ in range(n):
        row=[r.randrange(q) for _ in range(m)]
        row[j]=(-sum(row[k]*z[k] for k in range(m) if k!=j))%q
        A.append(row)
    return A,z

def lift(q,z):
    z=[x%q for x in z]
    m=len(z)
    j=next(i for i,x in enumerate(z) if x)
    t=[x*x%q for x in z]
    u=[0]*m
    u[j]=z[j]  # ±1, so z_j*u_j=1
    v=[1]+z+t+u
    return [[a*b%q for b in v] for a in v]

def geo_verify(q,A,W):
    m=len(A[0]);d=3*m+1
    if len(W)!=d or any(len(r)!=d or any(not 0<=a<q for a in r) for r in W):return False
    if W[0][0]!=1:return False
    if any(W[i][j]!=W[j][i] or W[i][j]!=(W[i][0]*W[0][j])%q for i in range(d) for j in range(d)):return False
    if any(W[0][m+1+i]!=W[i+1][i+1] or W[m+1+i][i+1]!=W[0][i+1] for i in range(m)):return False
    if any(sum(a*W[0][i+1] for i,a in enumerate(row))%q for row in A):return False
    return sum(W[i+1][2*m+1+i] for i in range(m))%q==1

def signed_project(q,A,W):
    if not geo_verify(q,A,W):return None
    z=[]
    for v in W[0][1:len(A[0])+1]:
        if v not in (0,1,q-1): return None
        z.append(-1 if v==q-1 else v)
    assert any(z) and sum(t*t for t in z)<=len(z)
    assert all(sum(a*b for a,b in zip(row,z))%q==0 for row in A)
    return z

class Compiler:
    def __init__(self,q):
        self.q=q;self.cnf=[];self.assignment=[]
    def cell(self,v):
        start=len(self.assignment);cell=list(range(start,start+self.q))
        self.assignment.extend(int(i==v) for i in range(self.q))
        self.cnf.append([(i,True) for i in cell])
        for i in range(self.q):
            for j in range(i):self.cnf.append([(cell[i],False),(cell[j],False)])
        return cell
    def eq(self,a,b):
        for x,y in zip(a,b):
            self.cnf.extend([[(x,False),(y,True)],[(x,True),(y,False)]])
    def force(self,a,v):self.cnf.append([(a[v],True)])
    def mul(self,a,b,c):
        for i in range(self.q):
            for j in range(self.q):self.cnf.append([(a[i],False),(b[j],False),(c[i*j%self.q],True)])
    def addweighted(self,a,b,c,coef):
        for i in range(self.q):
            for j in range(self.q):self.cnf.append([(a[i],False),(b[j],False),(c[(i+coef*j)%self.q],True)])

def compile_geo(q,A,W):
    m=len(A[0]);d=3*m+1;C=Compiler(q)
    cells=[[C.cell(W[i][j]) for j in range(d)] for i in range(d)]
    C.force(cells[0][0],1)
    for i in range(d):
        for j in range(d):
            C.eq(cells[i][j],cells[j][i])
            C.mul(cells[i][0],cells[0][j],cells[i][j])
    for i in range(m):
        C.eq(cells[0][m+1+i],cells[i+1][i+1])
        C.eq(cells[m+1+i][i+1],cells[0][i+1])
    for row in A:
        cur=C.cell(0);C.force(cur,0);val=0
        for i,coef in enumerate(row):
            val=(val+coef*W[0][i+1])%q
            nxt=C.cell(val);C.addweighted(cur,cells[0][i+1],nxt,coef);cur=nxt
        C.force(cur,0)
    cur=C.cell(0);C.force(cur,0);val=0
    for i in range(m):
        val=(val+W[i+1][2*m+1+i])%q
        nxt=C.cell(val);C.addweighted(cur,cells[i+1][2*m+1+i],nxt,1);cur=nxt
    C.force(cur,1)
    return C.cnf,C.assignment,cells

def sat(cnf,a):
    return all(any(bool(a[x])==p for x,p in c) for c in cnf)

def extract(q,cells,a):
    def read(c):
        hits=[i for i,x in enumerate(c) if a[x]]
        assert len(hits)==1
        return hits[0]
    return [[read(c) for c in row] for row in cells]
