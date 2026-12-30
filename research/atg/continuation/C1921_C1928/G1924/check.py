"""Pinned actual raw parser; wide sparse witness fibers and nonce support-range controls."""
from pathlib import Path
import importlib.util,sys,itertools,random,struct
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
HERE=Path(__file__).resolve().parent
spec=importlib.util.spec_from_file_location('proofkeys',HERE.parents[1]/'C1513_C1520/A1518/proofkeys.py')
P=importlib.util.module_from_spec(spec);sys.modules[spec.name]=P;spec.loader.exec_module(P)
rng=random.Random(1924);sk=Ed25519PrivateKey.from_private_bytes(rng.randbytes(32));pk=sk.public_key()
def msg(F,R):return b'G1924'+struct.pack('>I',len(F))+bytes(F)+bytes([len(R)])+R
def sign(F,R):return sk.sign(msg(F,R))
def check(F,R,c):pk.verify(c,msg(F,R));return True
def less(F,w):
    C=list(P.parse(F));b=P.unmark(w);n=len(b);C.append(tuple((n+i,1) for i in range(n)))
    for i in range(n):
        s=n+i
        if not b[i]:C.append(((s,0),));continue
        C.append(((s,0),(i,0)))
        for j in range(i):C.append(((s,0),(j,b[j])))
    return P.encode(tuple(C))
def lift(F,w,z):
    x=P.unmark(z);y=P.unmark(w);i=next(i for i,(a,b) in enumerate(zip(x,y)) if a!=b)
    assert x[:i]==y[:i] and x[i]==0 and y[i]==1
    v=P.mark(x+tuple(int(j==i) for j in range(len(x))))
    assert P.verify(less(F,w),v);return v
fibers=witnesses=comp=unique=rangehits=rangechoices=ordinary=exempt=0
# Deliberately unsorted widths. Unit clauses force every variable outside chosen free set;
# tautology on last index fixes actual dense width. Full raw fibers exactly these free options.
for width in [48,12,64,8,32,16,80,20]:
    for free_count in range(4):
        free=set(rng.sample(range(width),free_count)); fixed={i:rng.randrange(2) for i in range(width) if i not in free}
        C=[((i,v),) for i,v in sorted(fixed.items())]+[((width-1,0),(width-1,1))]
        F=P.encode(tuple(C));assert P.width(P.parse(F))==width
        W=[]
        for b in itertools.product((0,1),repeat=free_count):
            a=fixed|dict(zip(sorted(free),b));w=P.mark(tuple(a[i] for i in range(width)))
            assert P.verify(F,w);W.append(w);witnesses+=1
        W.sort(key=P.unmark);assert len(W)==2**free_count
        for j,w in enumerate(W):
            L=less(F,w)
            for z in W[:j]:
                t=lift(F,w,z);assert P.verify(L,t);comp+=1
                x=P.unmark(z);y=P.unmark(w)
                candidates=[i for i in range(width) if y[i]==1 and x[i]==0 and x[:i]==y[:i]]
                assert len(candidates)==1 and sum(P.unmark(t)[width:])==1;unique+=1
            # No raw F witness lies strictly before minimum; fixed actual witness list is exhaustive.
            if j==0:assert all(P.unmark(z)>=P.unmark(w) for z in W)
        fibers+=1
        # Frozen continuation returns arbitrary short candidate nonce as a function of retained W only.
        # Adversarial witness choice can see nonce; matching still possible for at most |W| values.
        outputs={w:rng.randrange(256) for w in W}; image=set(outputs.values())
        hits=0
        for R in range(256):
            chosen=next((w for w in W if outputs[w]==R),W[0]);hits+=outputs[chosen]==R
        assert hits==len(image) and hits<=len(W);rangehits+=hits;rangechoices+=256
        R=rng.randbytes(10);c=sign(F,R);assert check(F,R,c);ordinary+=1
        # A separate independently designated source label may carry short hidden tokens;
        # actual message/signature recognized independently of ordinary nonce range (toy only).
        Q=P.encode((((width-1,1),),));assert Q!=F
        R2=rng.randbytes(1);c2=sign(Q,R2);assert check(Q,R2,c2);exempt+=1
print(f'{fibers} genuine wide sparse raw fibers; {witnesses} actual complete marked words; {comp} exact Less witness lifts, {unique} unique selector checks')
print(f'{rangechoices} adversarial hidden nonce choices, {rangehits} actual attainable recovery values; {ordinary} ordinary and {exempt} independent-exempt signed literal fixtures')
print('Wide sparse fibers exact by unit clauses; exempt designation only fixture, no OWF hardness, production compiler or full model claim from tests.')
