"""Physical three-stage repeated-key inversion obstruction, actual Q and Resolution."""
from pathlib import Path
import sys,itertools,collections,tempfile,json,contextlib,io
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2001_C2008/G2004'),str(base/'recovery_20261230/R')]
import packed_q as Q
from er_charge import ER,canon
from check_er import check
N=Q.N
# At sixth bit: positive first literal 010 -> YES; negative 011 -> NO.
def literal_code(y):
    q=7+len(y);rows=[]
    for s in range(q):
        for a in range(4):
            if s<6: dst=s+1; act=(0,)*5+(2,)+(1,)*5
            elif s==6: dst=q if a==1 else q+1;act=(0,)*5+(1,)*6
            else: dst=q+1;act=(y[s-7],)+(0,)*4+(1,)*6
            for w in itertools.product(range(3),repeat=5):rows.append(N.Row(dst,act))
    code=N.serialize(tuple(rows),q,5);parsed=N.parse(code,5)
    assert parsed==(q,tuple(rows))
    return code,parsed

def payload(parsed):
    q,rows=parsed
    return tuple(rows[N.scan_index(s,0,(0,)*5)].actions[0] for s in range(7,q))
def packet(F,w=None):
    q,rows=parsed
    M=N.Machine(F,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)])
    H=[Q.snap(M)]
    while M.s<q:M.step();H.append(Q.snap(M))
    return Q.build(code,F,H,1,w)
def legal(F,rec,challenge=()):
    return Q.check_q(code,Q.mark(F),Q.mark([1]),Q.mark(challenge),rec,parsed)
def raw(rows):return N.encode_formula(tuple(tuple((abs(l)-1,l>0) for l in row) for row in rows))
def lit(i,b):return i if b else -i
# A small reversible circuit fixture: NOT, CNOT and Toffoli. The construction
# below works for arbitrary bounded fanin deterministic Boolean circuits.
h=3;p=2
# output wire, predecessor wires, truth function
gates=[(4,(1,2),lambda a,b:a&b),(5,(3,4),lambda a,b:a^b),
       (6,(2,5),lambda a,b:a^b),(7,(1,),lambda a:not a)]
outs=(7,6,5);w=7
def evalw(x):
    z=[None]+list(x)
    for j,ins,g in gates:
        assert j==len(z);z.append(int(g(*(z[i] for i in ins))))
    return tuple(z[1:])
def f(x):
    z=evalw(x);return tuple(z[i-1] for i in outs)
def gateRows(j,ins,g,off=0):
    return [tuple([lit(i+off,not b) for i,b in zip(ins,bs)]+[lit(j+off,g(*bs))])
            for bs in itertools.product((0,1),repeat=len(ins))]
def target(y):
    # Different prefix from G, actual raw historical grammar.
    return [(-1,1)]+[c for j,I,g in gates for c in gateRows(j,I,g)]+[(lit(i,b),) for i,b in zip(outs,y)]
G=raw([(i,-i) for i in range(1,h+p+1)])
assert len(set(map(f,itertools.product((0,1),repeat=h))))==2**h
# Two-copy actual source relation: shared seed x,t, duplicated projected
# inputs and all gate wires, fixed output y, exact difference selectors.
def functionality(y):
    seed=2*w
    H=[]
    for side in (0,1):
        off=side*w
        H += [tuple(lit(abs(l)+off,l>0) for l in c) for c in target(y)]
        for i in range(1,h+1):
            a=i+off; b=seed+i
            H.extend([(-a,b),(a,-b)])
    # Explicit shared seed padding occurrence, tautological.
    H.extend((seed+i,-(seed+i)) for i in range(h+1,h+p+1))
    sels=list(range(seed+h+p+1,seed+h+p+1+2*w));H.append(tuple(sels))
    for i in range(1,w+1):
        for b in (0,1):
            s=sels[2*(i-1)+b]
            H.extend([(-s,lit(i,b)),(-s,lit(i+w,not b))])
    n=sels[-1]
    # RUP producer with no extension vars. Independent historical checker
    # expands it to explicit resolution/weakening and verifies it.
    E=ER.__new__(ER);E.n=E.input_n=n;E.cnf=[canon(c) for c in H];E.db=[]
    E.occ=collections.defaultdict(list);E.units=[];E.idx={};E.rec=[];E.stats=collections.defaultdict(int);E.gates={}
    for c in E.cnf:E.add(c)
    for i in range(1,h+1):
        E.rup((-i,i+w));E.rup((i,-(i+w)))
    def split(c,I):
        if not I:return E.rup(c)
        i,*tail=I
        split(c+(i,),tail);split(c+(-i,),tail);return E.rup(c)
    for j,I,g in gates:
        split((-j,j+w),I);split((j,-(j+w)),I)
    for s in sels:E.rup((-s,))
    terminal=E.rup(())
    with tempfile.TemporaryDirectory() as t:
        a=Path(t)/'proof.json';b=Path(t)/'expanded.json'
        a.write_text(json.dumps({'format':'ER-RUP-v1','n_input':n,'cnf':E.cnf,'proof':E.rec,'terminal':terminal,'target':[]}))
        buf=io.StringIO()
        with contextlib.redirect_stdout(buf):check(a,b)
        print(buf.getvalue().replace(str(a),'proof.json').replace(str(b),'expanded.json'),end='')
        P=json.loads(b.read_text());assert all(r[0] in ('s','w','t') for r in P['proof'])
    return len(E.rec),len(raw(H))
counts=collections.Counter()
for y in itertools.product((0,1),repeat=h):
    code,parsed=literal_code(y)
    recovered=payload(parsed);assert recovered==y
    F=raw(target(recovered));first=packet(F)
    assert not first.yes and legal(F,first,())
    counts['first_actual_NO']+=1
    n,L=functionality(y);counts['proof_steps']+=n;counts['raw_proof_formula_bits']+=L
    for x in itertools.product((0,1),repeat=h):
        for t in itertools.product((0,1),repeat=p):
            old=packet(G,x+t)
            assert old.yes and legal(G,old)
            counts['old_actual_YES']+=1
            seed=tuple(Q.unmark(old.assignment));z=evalw(seed[:h])
            ok=f(seed[:h])==y
            assert N.raw_verify(F,z)==ok
            # Actual local source chooses repeated key only for a verifying x.
            if ok:
                assert not legal(F,first,z)
                # No alternative YES trace for this deterministic code.
                assert not first.yes and first.t==old.t==7
                counts['repeat_NO_rejected']+=1
                canonOld=packet(G,seed[:h]+(0,)*p)
                assert legal(G,canonOld) and canonOld.t==old.t and canonOld.trace==old.trace and canonOld.clock==old.clock
                assert evalw(tuple(Q.unmark(canonOld.assignment))[:h])==z
                counts['orbit_normalizations']+=1
            else:
                counts['wrong_key_witness_rejected']+=1
print(dict(counts))
print('physical parameterized code bits',len(code),'same 7-step terminal, dead-row payload decoded from literal table')
