from itertools import product
from random import Random
R=Random(2532)
def words(N):
    return [w for n in range(N+1) for w in product((0,1),repeat=n)]
def guard(Q,K,n):
    return n<=K or not any(Q(p) for p in range(n+1))
def run_table(N,accept,w):
    st=()
    for b in w:
        if st is None: continue
        st=st+(b,) if len(st)<N else None
    return st is not None and st in accept
checks=0
for p,K in product(range(6),range(4)):
    N=max(p,K); domain=words(N)
    Q=lambda x:x==p
    for _ in range(12):
        # one actual bounded language per control
        satSet={w for w in words(7) if R.randrange(2)==1}
        f=lambda w: (w in satSet) and guard(Q,K,len(w))
        accept={w for w in domain if f(w)}
        for w in words(7):
            assert run_table(N,accept,w)==f(w)
            checks+=1
print("Finite guarded DFA checks:",checks)
# Actual PaperII marked token stream. Parse literal raw pairs.
def literal(i,s):return ('010' if s else '011')+'100'*(i+1)+'101'
def pre(i):return '000'+literal(i,True)+'001'
def post(j):return '000'+literal(j,False)+'001'+'1'
def parse_pair(bits):
    if not bits.endswith('1'):raise ValueError()
    ts=[bits[i:i+3] for i in range(0,len(bits)-1,3)]
    pos=0; lits=[]
    for _ in range(2):
        assert ts[pos]=='000'; pos+=1
        sign=(ts[pos]=='010'); assert ts[pos] in ('010','011');pos+=1
        j=0
        while ts[pos]=='100':j+=1;pos+=1
        assert ts[pos]=='101' and j>0;pos+=1
        assert ts[pos]=='001';pos+=1
        lits.append((j-1,sign))
    assert pos==len(ts)
    return lits
checks=0
for i,j in product(range(48),repeat=2):
    F=pre(i)+post(j)
    lits=parse_pair(F)
    a=[k==i for k in range(max(i,j)+1)]
    assert all(a[k]==s for k,s in lits)==(i!=j)
    checks+=1
print("Actual raw unary prefix/suffix witness checks:",checks)
