"""Joint metadata versus signed collapsed source labels.
Reads actual native source controls; no global full-diagram oracle.
Sparse/low-dimensional linear-algebra checks, standard Python only.
"""
from pathlib import Path
import argparse, ast, json
from itertools import product
from fractions import Fraction
HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("--source-log",type=Path,default=HERE/"Synchronous.log")
parser.add_argument("--output",type=Path,default=HERE/"sync_model.json")
args=parser.parse_args()
raw=args.source_log.read_text()
def read_list(start):
    i=raw.index("[[",start);depth=0
    for j in range(i,len(raw)):
        depth+=int(raw[j]=="[")-int(raw[j]=="]")
        if depth==0:return ast.literal_eval(raw[i:j+1]),j+1
    raise ValueError("missing closing bracket")
rows,pos=read_list(0)
domains,pos=read_list(pos)
assert len(rows)==4 and all(len(r)==11 and r[-1]==1 for r in rows)
assert domains==[[1]*(2**n) for n in range(4)]
R={(r[0],r[1]):r for r in rows}
# The actual native term columns are zero,one,A,B,AND,EQ(A,B),
# EQ(A,A), selected Skolem reply bit, full check.
W={(0,0):2,(0,1):-1,(1,0):-1,(1,1):1}
def agg(f):return sum(W[x]*f(x) for x in W)
totals=[agg(lambda x:R[x][j]) for j in range(2,10)]
assert totals==[0,1,0,0,1,3,1,-1]
assert agg(lambda x:1-x[0])==1 # selected challenge tag equals q1 after aggregation
assert agg(lambda x:x[0])==0 and agg(lambda x:x[1])==0

def mat(n,m,f):return [[f(i,j) for j in range(m)] for i in range(n)]
def eye(n):return mat(n,n,lambda i,j:int(i==j))
def zero(n,m):return mat(n,m,lambda i,j:0)
def transpose(A):return [list(c) for c in zip(*A)]
def mm(A,B):return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def scale(k,A):return [[k*x for x in r] for r in A]
def add(A,B):return [[x+y for x,y in zip(r,s)] for r,s in zip(A,B)]
def sub(A,B):return add(A,scale(-1,B))
def sum_mat(xs,n):
    z=zero(n,n)
    for A in xs:z=add(z,A)
    return z
def kron(A,B):return [[a*b for a in ra for b in rb] for ra in A for rb in B]
def kp(A,n):
    z=[[1]]
    for _ in range(n):z=kron(z,A)
    return z
def rank(A,p):
    a=[[x%p for x in row] for row in A]; n=len(a); m=len(a[0]); r=0
    for j in range(m):
        i=next((i for i in range(r,n) if a[i][j]),None)
        if i is None:continue
        a[i],a[r]=a[r],a[i]
        a[r]=[x*pow(a[r][j],-1,p)%p for x in a[r]]
        for i in range(r+1,n):
            c=a[i][j]
            if c:a[i]=[(x-c*y)%p for x,y in zip(a[i],a[r])]
        r+=1
        if r==n:break
    return r

# Actual L1484 companion-codebook subcase: J for x²+3x+1,
# irreducible at 2 and3. Codewords C_v=v0 I+v1 J.
I2=eye(2)
J=[[0,-1],[1,-3]]
code=[add(scale(a,I2),scale(b,J)) for a,b in product((0,1),repeat=2)]
for p in (2,3):
    for i,j in product(range(4),repeat=2):
        assert rank(sub(code[i],code[j]),p)==(0 if i==j else 2)
# Label full actual challenges q0=empty padded00, q1=[1,1].
# Selected input aggregate identical to fixed q1 under this *matrix*
# encoding, even though actual selected s output projection differs.
def agg_matrix(f):return sum_mat((scale(W[x],f(x)) for x in W),2)
C0,C1=code[0],code[3]
assert agg_matrix(lambda x:C0 if x[0] else C1)==C1
assert agg_matrix(lambda x:C1)==C1
assert agg_matrix(lambda x:scale(R[x][9],I2))==scale(-1,I2)
assert agg_matrix(lambda x:scale(R[x][5],I2))==zero(2,2)
# At bit labels old L1484 integral selector polynomial on collapsed
# aggregate sees zero; true signed source output is full unit rank.
assert agg_matrix(lambda x:scale(R[x][6],I2))==I2
# Local p-unit projector equality on aggregate zeros gives I2;
# true signed sum of individual exact equalities is 3I2.
assert agg_matrix(lambda x:scale(R[x][7],I2))==scale(3,I2)
for p in (2,3,5,7): assert rank(I2,p)==2

# Actual arbitrary-width same-formula independent witness source:
# J_m = [[m,-1^t],[-1,I]], integer unimodular, marginals e_0.
def joint(m):
    return mat(m,m,lambda i,j:m if i==j==0 else (-1 if (i==0) != (j==0) else int(i==j)))
def triangular(m,sign):
    return mat(m,m,lambda i,j:int(i==j)+(sign if i==0 and j>0 else 0))

joint_controls=0
for m in (2,4,8,16):
    L=triangular(m,-1); Li=triangular(m,1)
    X=joint(m)
    assert X==mm(L,transpose(L))
    assert mm(L,Li)==eye(m)
    Xi=mm(transpose(Li),Li)
    assert mm(X,Xi)==eye(m)
    assert [sum(r) for r in X]==[1]+[0]*(m-1)
    assert [sum(c) for c in zip(*X)]==[1]+[0]*(m-1)
    assert sum(X[i][i] for i in range(m))==2*m-1 # old equality aggregate
    # fixed nonzero label test, then old selector AND: marginals vanish,
    # synchronized diagonal entry is a primitive1.
    for i in range(1,m):assert X[i][i]==1 and sum(X[i])==0 and sum(r[i] for r in X)==0
    for N in range(1,7):
        if m**N>64:continue
        Z=kp(X,N)
        Zi=kp(Xi,N)
        n=m**N
        assert mm(Z,Zi)==eye(n)
        for p in (2,3,5,7):
            assert rank(Z,p)==n
            assert rank(eye(n),p)==n # equality kernel / local summand lower bound
            joint_controls+=2
        assert [sum(r) for r in Z]==[1]+[0]*(n-1)
        assert [sum(c) for c in zip(*Z)]==[1]+[0]*(n-1)

# Walsh difference annihilates every proper marginal while a full
# n-input conjunction (old selector chain) is primitive after contraction.
walsh_controls=0
for n in range(1,9):
    for I in product((0,1),repeat=n):
        if all(I):continue
        axes=[i for i,x in enumerate(I) if x]
        marginal={}
        for x in product((0,1),repeat=n):
            a=tuple(x[i] for i in axes)
            marginal[a]=marginal.get(a,0)+(-1)**sum(x)
        assert all(a==0 for a in marginal.values())
        walsh_controls+=1
    assert sum((-1)**sum(x) for x in product((0,1),repeat=n) if all(x))==(-1)**n
print("actual signed term totals [0,1,A,B,AND,EQ,EQdiag,selectedSkolem] =",totals)
print("selected challenge aggregate equals q1; selected Skolem bit aggregate -1 differs from fixed s(q1)=0")
print(f"{joint_controls} full-rank modular joint/equality power controls; {walsh_controls} proper-marginal cancellations")
out={"source_rows":rows,"signed_joint_weights":[[2,-1],[-1,1]],
     "signed_term_totals":totals,"actual_width_domain_controls":domains,
     "companion_matrix":J,"tag1_code":C1,
     "general_joint_formula":"J_m=L_m L_m^T, L_m=[[1,-1^T],[0,I]]",
     "placement":[0,1],"rank_power":"m^N over every field"}
args.output.write_text(json.dumps(out,indent=2)+"\n")
