from itertools import product
from random import Random
R=Random(1523);controls=[0,0,0,0]
def raw(f):
    z=[]
    for c in f:
        z.extend((0,0,0))
        for j,p in c:z.extend((0,1,0 if p else 1)+(1,0,0)*(j+1)+(1,0,1))
        z.extend((0,0,1))
    return tuple(z+[1])
def parse_raw(z):
    i=0;f=[]
    while z[i:]!=(1,):
        assert z[i:i+3]==(0,0,0);i+=3;c=[]
        while z[i:i+3]!=(0,0,1):
            assert z[i:i+2]==(0,1);p=not z[i+2];i+=3;j=0
            while z[i:i+3]==(1,0,0):j+=1;i+=3
            assert j>0 and z[i:i+3]==(1,0,1);i+=3;c.append((j-1,p))
        i+=3;f.append(c)
    return f
def val(f,x):return all(any(x[j]==p for j,p in cl) for cl in f)
def ev(C,b):
    out=[]
    for kind,z in C:
        out.append(b[z] if kind=='leaf' else True if kind=='true' else False if kind=='false' else
                   all(out[i] for i in z) if kind=='and' else any(out[i] for i in z))
    return out
def compile(C,B):
    k=len(C);cnf=[[(k-1,True)]];off=k;loc={}
    for i,(kind,arg) in enumerate(C):
        if kind=='and':
            cnf += [[(i,False),(j,True)] for j in arg]
        elif kind=='or':
            cnf.append([(i,False)]+[(j,True) for j in arg])
        elif kind=='false':cnf.append([(i,False)])
        elif kind=='leaf':
            f=B[arg];n=max((j+1 for cl in f for j,p in cl),default=0)
            loc[i]=(off,n)
            cnf += [[(i,False)]+[(off+j,p) for j,p in cl] for cl in f];off+=n
    # canonical width positions
    cnf += [[(i,True),(i,False)] for i in range(off)]
    return cnf,loc,off
def lift(C,B,b,w,CNF,loc,n):
    out=ev(C,b);assert out[-1]
    a=[0]*n
    a[:len(C)]=out
    for i,(s,l) in loc.items():
        if out[i]:a[s:s+l]=w[C[i][1]]
    assert val(CNF,a)
    return a
def project(C,B,a,CNF,loc):
    assert val(CNF,a)
    k=len(B);b=[False]*k;w={}
    for i,(s,l) in loc.items():
        if a[i]:
            j=C[i][1];b[j]=True;w[j]=a[s:s+l];assert val(B[j],w[j])
    assert ev(C,b)[-1]
    return b,w
for _ in range(180):
    k=3
    B=[R.choice(([],[[]],[[(0,True)]],[[(0,False)]],[[(0,True),(0,False)]])) for i in range(k)]
    C=[('leaf',R.randrange(k)) for i in range(3)]
    for j in range(3,7):
        kind=R.choice(('leaf','and','or','true','false'))
        arg=R.randrange(k) if kind=='leaf' else tuple(R.randrange(j) for _ in range(R.randrange(4))) if kind in ('and','or') else None
        C.append((kind,arg))
    f,loc,n=compile(C,B);assert parse_raw(raw(f))==f
    ws={}
    for j,F in enumerate(B):
        m=max((i+1 for cl in F for i,p in cl),default=0)
        a=next((z for z in product((0,1),repeat=m) if val(F,z)),None)
        if a is not None:ws[j]=list(a)
    b=[j in ws for j in range(k)]
    assert n<=14
    brute=0
    for a in product((0,1),repeat=n):
        if val(f,a):
            brute+=1;project(C,B,a,f,loc);controls[0]+=1
    assert bool(brute)==bool(ev(C,b)[-1]);controls[1]+=1
    if ev(C,b)[-1]:
        a=lift(C,B,b,ws,f,loc,n)
        project(C,B,a,f,loc);controls[2]+=1
    # finite DNF table agrees with circuit for every truth assignment.
    table=[v for v in product((False,True),repeat=k) if ev(C,v)[-1]]
    for a in product((False,True),repeat=k):
        assert ev(C,a)[-1]==any(all(not x or y for x,y in zip(v,a)) for v in table)
        controls[3]+=1
# Long DAG sharing and many copies use only two type witnesses.
B=[[[(0,True)]],[[(0,False)]]]
C=[('leaf',0),('leaf',1)]
for j in range(2,2000):
    C.append(('or' if j%3==0 else 'and',(j-1,j-2)))
f,loc,n=compile(C,B)
assert ev(C,[True,True])[-1] and lift(C,B,[True,True],{0:[1],1:[0]},f,loc,n)
controls[2]+=1
print('exhaustive marked projections, circuit normal forms, actual sections, finite table identities:',*controls)
