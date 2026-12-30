import itertools,random,sys
from pathlib import Path
p=Path(__file__).resolve().parents[2]/'C2009_C2016/G2012'
sys.path.insert(0,str(p))
import outer as Q
N=Q.N;P=Q.P
rng=random.Random(2121)
# Independent iterators for the actual formed binary notation recurrences.
def trail(n):
    if not n:return 0
    z=0
    for i,b in enumerate(bin(n)[2:]):
        z=z+1 if b=='1' else 0
        assert z<=i+1
    return z
def stripHigh(n):
    if not n:return 0
    z=0
    for i,b in enumerate(bin(n)[2:]):
        z=2*z+(int(b) if i else 0)
    return z
def skip(n):return n>>(2*trail(n)+1)
def sign(n):return (skip(n)>>2)&1
def assignment(n):
    for _ in range(4):n=skip(n)
    return stripHigh(n>>(trail(n)+1))
def fields_packet(ts):
    out=bytearray()
    for a in ts:out.extend(Q.frame(a))
    return Q.mark(out)
framechecks=redactions=roundtrips=0
for _ in range(1000):
    s=rng.randrange(2);a=Q.mark(tuple(rng.randrange(2) for _ in range(rng.randrange(30))))
    def priv():return bytearray(rng.randrange(2) for _ in range(rng.randrange(100)))
    fs=[priv(),bytearray([s]),priv(),priv(),a]
    z=fields_packet(fs);n=Q.wordnum(z)
    assert Q.numword(n)==z and Q.fields(z)==fs
    assert sign(n)==s and assignment(n)==Q.wordnum(a)
    fs2=[priv(),bytearray([s]),priv(),priv(),a]
    z2=Q.wordnum(fields_packet(fs2))
    assert (sign(n),assignment(n))==(sign(z2),assignment(z2))
    # Exact source demo: ordinary formed sign+assignment+deadPacket*0.
    assert sign(n)+assignment(n)+n*0==s+Q.wordnum(a)
    redactions+=1;framechecks+=1
for _ in range(1000):
    n=rng.randrange(1<<rng.randrange(1,300))
    assert Q.wordnum(Q.numword(n))==n
    roundtrips+=1
assert sign(0)==assignment(0)==0
def machine(q,yes):
    rows=[N.Row(s+1 if s+1<q else q if yes else q+1,(1,0,2,0,1,2,2,0,1,2,1))
       for s in range(q) for a in range(4) for W in itertools.product(range(3),repeat=5)]
    return N.serialize(rows,q,5)
def physical(E,F):
    q,r=N.parse(E,5);M=N.Machine(F,5,q,lambda s,a,w:r[N.scan_index(s,a,w)])
    R=[P.snap(M)]
    while M.s<q:M.step();R.append(P.snap(M))
    return R
genuine=local=guard=0;lengths=[]
# Different genuine cores, degrees, raw widths, true YES and local-safe NO.
for C,v in [([[(0,1)]],(1,)),([[(0,0),(1,1)]],(0,0)),([[(1,1)]],(0,1))]:
    F=N.encode_formula(C);Fm=Q.mark(F)
    for q in (1,2,3):
      for yes in (False,True):
        E=machine(q,yes);ep=N.parse(E,5);U=Q.mark((1,)*2)
        rec=P.build(E,F,physical(E,F),2,v if yes else None);packet=Q.packet(rec)
        n=Q.wordnum(packet)
        assert Q.decode(E,Fm,U,packet,ep)==rec
        assert sign(n)==int(yes) and assignment(n)==Q.wordnum(rec.assignment)
        for w in (Q.mark(v),Q.mark(()),bytearray()):
            expect=P.check_q(E,Fm,U,w,rec,ep)
            assert Q.qcheck(E,U,Fm,w,packet,ep)==expect
            if expect:
                assert Q.qnum(*(Q.wordnum(x) for x in (E,U,Fm,w,packet)))
                local+=1
        genuine+=1;lengths.append(len(packet))
        assert Q.qcheck(E,U,bytearray(),bytearray(),bytearray(),ep)
        guard+=1
print('five-field projection/marker roundtrip',framechecks,'private-field redactions',redactions,'numeric inverse tests',roundtrips)
print('actual full native Q packets',genuine,'genuine passing numeric local checks',local,'guard checks',guard,'packet bit range',min(lengths),max(lengths))
