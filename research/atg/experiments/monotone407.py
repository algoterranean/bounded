"""G407 monotone distinct-three projection and bounded static rank controls."""
import itertools,random,sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import cnf,parse,V
P=(1,2,3);R=(1,2,4);s=14; rng=random.Random(407)
def pair(a,b):
    return [(a,b,c) for c in (5,6,7)]+[(-5,-6,-7)]+[(-a,-b,-e) for e in (8,9,10)]+[(8,9,10)]
def truth(F,x):
    return all(any(x[abs(l)-1]==int(l>0) for l in c) for c in F)
def mapper(l):
    i=abs(l);return 10+2*i-(l>0)
def parse_positions(raw):
    pos={};cur=[];name=0;sgn=None
    for t in range(0,len(raw),3):
        tok=int(raw[t:t+3],2)
        if tok==0:cur=[]
        elif tok in (2,3):sgn=1 if tok==2 else -1;name=0
        elif tok==4:name+=1
        elif tok==5:cur.append(sgn*name)
        elif tok==1:
            assert len(cur)==3 and len(set(map(abs,cur)))==3
            pos[t]=tuple(map(mapper,cur))
    return pos
def reduction(raw):
    n=len(raw);N=n+1;M=10+2*N;B=3*(M+2)+2+s*(s+1)
    leading=[c for i in range(1,N+1) for c in pair(10+2*i-1,10+2*i)]
    pos=parse_positions(raw)
    leading.extend(pos.get(t,P) for t in range(n));leading.append((1,2,M))
    out=[]
    for c in leading:
        g=B-(2+sum(abs(l)+2 for l in c));h=g%s;j=(g-h*(s+1))//s
        assert j>=0 and j*s+h*(s+1)==g
        slot=cnf([c])+cnf([P])*j+cnf([R])*h
        assert len(slot)==3*B
        out.append(slot)
    return ''.join(out),M
pair_checks=0
for a,b in itertools.product((0,1),repeat=2):
    count=0
    for H in itertools.product((0,1),repeat=6):
        x=[1,0,0,0]+list(H)+[a,b]
        ok=truth(pair(11,12),x)
        if ok: assert a!=b
        count+=ok;pair_checks+=1
    assert bool(count)==(a!=b)
for j in range(50):
    m=4
    F=[tuple(rng.choice((-1,1))*i for i in rng.sample(range(1,m+1),3)) for _ in range(rng.randrange(1,5))]
    # All complementary pair choices tested; this includes reverse projection.
    for w in itertools.product((0,1),repeat=m):
        x=[1,0,0,0,0,0,0,1,1,1]+[b for a in w for b in (a,1-a)]
        assert truth([tuple(map(mapper,c)) for c in F],x)==truth(F,w)
    if j<5:
        raw=cnf(F);rr,M=reduction(raw);clauses,mm=parse(rr)
        assert mm==M and all(len(c)==3 and len(set(map(abs,c)))==3 and (all(l>0 for l in c) or all(l<0 for l in c)) for c in clauses)
        for w in itertools.product((0,1),repeat=m):
            if truth(F,w):
                ww=list(w)+[0]*(len(raw)+1-m)
                x=[1,0,0,0,0,0,0,1,1,1]+[b for a in ww for b in (a,1-a)]
                assert V(rr,''.join(map(str,x)));break
# Pure static rank/carry semantics, bounded powers only.
for M in range(1,101):
    c=M.bit_length();powers=[2**j for j in range(c+1)]
    assert powers[-1]<=2*M
    rows=[tuple((a//powers[j])%2 for j in range(c)) for a in range(M+1)]
    assert len(set(rows))==M+1
    for a in range(M):
        assert rows[a+1]==tuple(rows[a][j]^(a%powers[j]==powers[j]-1) for j in range(c))
print(f"passed {pair_checks} pair gadget valuations, 50 projection cases, 5 full native raw/V cases and 100 rank/carry matrices")
