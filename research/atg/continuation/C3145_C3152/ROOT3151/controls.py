"""Exact original sparse ring equations, constant specialization,
actual field witnesses and a false IPS that passes every GF4 nonbinary witness."""
from itertools import product
from pathlib import Path
import sys,contextlib,io
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3145_C3152/G3148'))
import ns3148 as NS
prior=base/'C3057_C3064/ROOT3063/controls.py'
with contextlib.redirect_stdout(io.StringIO()):
    env={'__file__':str(prior)}
    exec(compile(prior.read_text().split('cases=')[0],str(prior),'exec'),env)
P=env['P']; eval_p=env['eval_p']; dims_eq=env['dims_eq']
M=(1,0,0,1,0,1,1,1)
def rank1(f):return tuple(f[i]&f[2+j]&f[4+h] for i,j,h in product(range(2),repeat=3))
rep={rank1(f):f for f in product((0,1),repeat=6)}
r2={tuple(x^y for x,y in zip(a,b)):(rep[a],rep[b]) for a,b in product(rep,repeat=2)}
assert M not in r2
a=next(x for x in rep if tuple(i^j for i,j in zip(M,x)) in r2)
w3=rep[a]+sum(r2[tuple(i^j for i,j in zip(M,a))],())
w4=(1,2,3,1,1,2,1,3,2,1,1,3)
assert not any(eval_p(M,dims_eq((2,2,2),3)[1],w3,0b111)[:8])
assert not any(eval_p(M,dims_eq((2,2,2),2)[1],w4,0b111)[:8])
print('binary multiplication rank-one support',len(rep),'two-sum support',len(r2),'actual rank-three binary factors',w3)

def diag(n):return tuple(int(i==j==h) for i,j,h in product(range(n),repeat=3))
def split(d):
    n=d+2;T=tuple((int(i==j==h) if max(i,j,h)<d else
                M[(i-d)*4+(j-d)*2+h-d] if min(i,j,h)>=d else 0)
                   for i,j,h in product(range(n),repeat=3))
    k=d+2;v=[]
    for r in range(d):
        v+=list(tuple(int(i==r)for i in range(n))*3)
    for r in range(2):
        for j in range(3):v += [0]*d+list(w4[6*r+2*j:6*r+2*j+2])
    return T,k,tuple(v)

def specialize(Po,mapping):
    Q=set()
    for mon in Po:
        vals=[mapping[x] for x in mon]
        if 0 in vals:continue
        q=tuple(sorted(x[0] for x in vals if isinstance(x,tuple)))
        NS.toggle(Q,q)
    return Q

cnt=0;totalmax=0
for d in range(2,9):
    T,k,v=split(d);n=d+2
    nv,eq=NS.eqpoly(T,(n,n,n),k)
    assert len(v)==nv and not any(eval_p(T,dims_eq((n,n,n),k)[1],v,0b111)[:len(T)])
    packet=bytes([b for a in v for b in (a&1,(a>>1)&1)]+[1])
    assert len(packet)==2*nv+1 and any(x>=2 for x in v)
    mp={}
    for l,j,i in product(range(k),range(3),range(n)):
        idx=l*3*n+j*n+i
        if l<d-1:mp[idx]=(l*3*d+j*d+i,)if i<d else 0
        else:mp[idx]=w3[(l-(d-1))*6+2*j+i-d]if i>=d else 0
    no,old=NS.eqpoly(diag(d),(d,d,d),d-1)
    for idx,(i,j,h) in enumerate(product(range(n),repeat=3)):
        expect=set(old[i*d*d+j*d+h])if max(i,j,h)<d else set()
        assert specialize(eq[idx],mp)==expect;cnt+=1
    for i in range(nv):
        x=mp[i];expect=set(old[d**3+x[0]])if isinstance(x,tuple)else set()
        assert specialize(eq[len(T)+i],mp)==expect;cnt+=1
    print('d',d,'rank threshold',k,'dense bits',len(T),'actual GF4 bits',len(packet),'equations specialized',len(eq))
    totalmax=max(totalmax,len(packet))
print('exact sparse polynomial specialization checks',cnt,'max GF4 packet',totalmax)

# False formal IPS on a positive 1x1x1, rank 1 tensor; supplied nonbinary
# point is obtained by rescaling an ordinary rank-one factor.
d=(1,1,1);k=1;T=(1,);n,mon=dims_eq(d,k)
G=[(1,0,0)]
def gate(op,a=0,b=0):
    G.append((op,a,b));return len(G)-1
one=0;acc=one
for j in range(n):
    z=gate(2,n+len(T)+j)
    acc=gate(4,acc,gate(3,one,z))
out=gate(3,one,acc)
D=3*env['syn_degree'](G);m=max(4,(D+1).bit_length()+3);f=P.getirr(m)
wire=P.code(G);pkt=P.enc([wire,P.bits(f,m+1)])
assert P.parser(wire,n+len(T)+n)==G and P.irr(f,m)
positive=0;nonbinary=0
for w in product(range(4),repeat=n):
    e=eval_p(T,mon,w,0b111)
    if e[0]:continue
    assert P.evalg(G,list(w)+[0]*(len(T)+n),0b111)==0
    val=P.evalg(G,list(w)+e,0b111)
    if any(z>=2 for z in w):
        nonbinary+=1;assert val==1
    else:
        positive+=1;assert val==0
assert P.evalg(G,[1]*n+eval_p(T,mon,[1]*n,f),f)==0
print('false actual full IPS',len(G),'gates',len(pkt),'packet bits','GF4 nonbinary decomposition passes',nonbinary,'binary decomposition rejects',positive,'actual paid field rejects at binary point')
