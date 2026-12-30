from pathlib import Path
from itertools import product
import importlib.util,sys
p=Path(__file__).resolve().parents[2]/"C1785_C1792"/"D1785"/"ef_operational.py"
sp=importlib.util.spec_from_file_location("g1795ef",p)
D=importlib.util.module_from_spec(sp);sys.modules[sp.name]=D;sp.loader.exec_module(D)
A=D.A
F0=A.encode((((0,1),),((0,0),)))
H0=D.rawgoal(F0)
def response(b):
    return [D.ext(j+1,D.T if z else D.B) for j,z in enumerate(b)]+[D.ax(H0)]
def extract(P):
    return tuple(int(row[3]==D.T) for row in P[:-1])
def raw(b):
    return A.encode(tuple(((2*j+int(z),1),(2*j+int(z),0)) for j,z in enumerate(b)))
def check_w(F):
    C=A.parse(F)
    assert C is not None
    assert A.verify(F,A.mark((0,)*A.width(C)))
# Real fixed EF checker accepts every dummy response, each gives distinct raw SAT key.
count=rows=0
for m in range(1,8):
    seen=set()
    for b in product([0,1],repeat=m):
        P=response(b)
        yes,h=D.run(D.code(),{"p":"paid","F":F0,"z":D.serial(P)})
        assert yes and D.check(D.code(),{"p":"paid","F":F0,"z":D.serial(P)},h)
        assert extract(P)==b
        F=raw(extract(P))
        check_w(F);seen.add(F)
        count+=1;rows+=len(h)
    assert len(seen)==2**m
# Nonlinear/adaptive sensors: checksum 2 bits computed from entire actual proof,
# then one actual selected extension bit; arbitrary positive witness use at next step.
def sensor1(P):
    b=extract(P);return sum((i+1)*(z ^ b[(i+1)%len(b)]) for i,z in enumerate(b))%4
def sensor2(P,c):
    b=extract(P);return b[c%len(b)]
def candidate(c,z):
    return raw((c&1,(c>>1)&1,z,((c&1)&z)))
menu={candidate(c,z) for c in range(4) for z in range(2)}
assert len(menu)==8
for F in menu:check_w(F)
cover=0
for m in range(1,11):
    for b in product([0,1],repeat=m):
        P=response(b);c=sensor1(P);z=sensor2(P,c)
        assert candidate(c,z) in menu
        cover+=1
# Exact paid sufficient bound, not an assertion about all learner source costs.
bounds=0
for n in range(2,12):
    N=n+2
    for h in range(1,6):
        for k in range(1,4):
            for v in range(1,4):
                d=k*v*h+4
                assert 16*N**(k*v*h)<=N**d
                bounds+=1
print(f"{count} distinct genuine EF reply/raw-key fixtures, {rows} actual local op rows; {cover} actual adaptive sensor coverage checks, {len(menu)} abstract raw keys; {bounds} paid cap checks")
