from pathlib import Path
import importlib.util,sys
from random import Random
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
rng=Random(1845)
p=Path(__file__).resolve().parents[2]/'C1513_C1520/A1518/proofkeys.py'
sp=importlib.util.spec_from_file_location('a1845raw',p)
P=importlib.util.module_from_spec(sp);sys.modules[sp.name]=P;sp.loader.exec_module(P)

def evaluate(gates,a):
    v=list(a)
    for op,i,j in gates:
        v.append((v[i]&v[j]) if op=='a' else (v[i]|v[j]))
    return v[-1]

# Check exact abstract subcut criterion exhaustively; high signed atoms allowed.
circuits=masks=valid_subcuts=0
for _ in range(450):
    t=rng.randrange(2,9)
    gates=[(rng.choice(('a','o')),rng.randrange(t+i),rng.randrange(t+i))
           for i in range(rng.randrange(1,16))]
    D={i for i in range(t) if rng.randrange(2)}
    ranks=[rng.randrange(1,9) for i in range(t)];r=rng.randrange(1,10)
    L={i for i in D if ranks[i]<r}
    iscut=not evaluate(gates,[int(i not in L) for i in range(t)])
    avoids=False
    for a in product((0,1),repeat=t):
        if evaluate(gates,a):
            masks+=1
            hit=any(a[i] for i in L)
            if not hit:avoids=True
            if iscut:assert hit
    assert iscut == (not avoids)
    valid_subcuts+=iscut;circuits+=1

def frame(*fs):
    return b''.join(len(x).to_bytes(8,'big')+x for x in fs)
def child_message(H):
    return frame(b'actual-child-raw',bytes(H))
def master_message(k,B):
    # exact actual framed-message signature fixture, not full native Cook CNF of EUF
    return frame(b'actual-reflection-fixture',k.public_bytes_raw(),bytes(B))
def small_atom(i):
    return P.encode(tuple([((0,1),)] + [((0,0),(0,1))]*i))
def make_receipt(H,rows,pad):
    # Guarded independently allocated atom blocks and explicit monotone CNF.
    t=len(H);off=t;C=[tuple((i,1) for i in row) for row in rows]
    widths=[]
    for i,h in enumerate(H):
        cl=P.parse(h);w=P.width(cl);widths.append(w)
        for c in cl:C.append(((i,0),)+tuple((off+v,b) for v,b in c))
        off+=w
    C += [((0,0),(0,1))]*pad
    return P.encode(tuple(C)),widths
def project(F,H,rows,pad,w):
    F0,widths=make_receipt(H,rows,pad)
    assert F==F0 and P.verify(F,P.mark(tuple(w)))
    mask=w[:len(H)]
    assert all(any(mask[i] for i in row) for row in rows)
    answer={};off=len(H)
    for i,n in enumerate(widths):
        wi=tuple(w[off:off+n]);off+=n
        if mask[i]:
            wi=P.mark(wi)
            assert P.verify(H[i],wi)
            answer[i]=wi
    assert off==len(w)
    return answer
def child_cert(sk,H,D):
    return {i:sk.sign(child_message(H[i])) for i in D}
def verify_child(pk,F,H,rows,pad,D,s):
    assert make_receipt(H,rows,pad)[0]==F and D==set(s)
    assert any(all(i in D for i in row) for row in rows)
    for i in D:pk.verify(s[i],child_message(H[i]))

# Actual descending signed identities even though every reflected raw F and
# explicitly signed master carrier is larger than current literal source atom.
# Deliberately unsafe pairs test actual projections, no claim secure authorization.
chains=steps=actual_child_tokens=master_tokens=genuine_masks=rawbits=carrierbytes=0
for trial in range(12):
    depth=rng.randrange(4,11)
    q=Ed25519PrivateKey.generate()
    key=[Ed25519PrivateKey.generate() for _ in range(depth)]
    H=[small_atom(i+1) for i in range(depth)]
    allseen=set()
    for i in reversed(range(1,depth)):
        source=(key[i].public_key().public_bytes_raw(),bytes(H[i]))
        assert source not in allseen;allseen.add(source)
        # Source proof fixture references arbitrarily larger child F' and B,
        # but its low-ranked mandatory atom is H[i-1].
        high=[small_atom(10+trial+j) for j in range(3)]
        hs=[H[i-1]]+high;rows=[(0,),(1,2,3)];D={0,1,2,3};pad=100+trial*101+i*13
        F,widths=make_receipt(hs,rows,pad)
        z=child_cert(key[i-1],hs,D)
        verify_child(key[i-1].public_key(),F,hs,rows,pad,D,z)
        actual_child_tokens+=len(z)
        B=bytes(F)+b'B'*(4096+131*trial)
        m=master_message(key[i-1].public_key(),B);sig=q.sign(m)
        q.public_key().verify(sig,m);master_tokens+=1
        assert len(B)>len(F)>len(H[i])
        rank=[1<<(100+i-1),1<<(200+i),1<<(201+i),1<<(202+i)]
        r=1<<(100+i)
        L={j for j in D if rank[j]<r}
        assert L=={0} and any(all(j in L for j in row) for row in rows)
        successful=None
        for mask in product((0,1),repeat=4):
            if not all(any(mask[j] for j in row) for row in rows):continue
            w=tuple(mask)+tuple(v for width in widths for v in [1]*width)
            A=project(F,hs,rows,pad,w)
            j=min(set(A)&L)
            key[i-1].public_key().verify(z[j],child_message(hs[j]))
            assert hs[j]==H[i-1] and rank[j]<r
            successful=(key[i-1].public_key().public_bytes_raw(),bytes(hs[j]))
            genuine_masks+=1
        assert successful not in allseen
        steps+=1;rawbits+=len(F);carrierbytes+=len(B)
    chains+=1
print(f'{circuits} exhaustive monotone circuit fixtures; {masks} positive masks; {valid_subcuts} valid lower-ranked cuts')
print(f'{chains} actual long-reflection descent fixtures; {steps} descent links; {genuine_masks} actual marked witness projections; {actual_child_tokens} genuine child signature checks; {master_tokens} exact master carrier checks; {rawbits} projected raw bits; {carrierbytes} explicit signed carrier bytes')
# Independently endorsed actual atom-cut mode. One literal old negative atom
# (contradictory units) and arbitrary new branches. Actual SAT witness
# exhaustive check on raw variables (padding changes raw width, not variables);
# independently signed master labels only on selected old cores.
oldmode=oldmask=oldraw=0
q=Ed25519PrivateKey.generate()
for tr in range(50):
    # Each selected old negative atom is contradiction, other atoms can be SAT.
    # Two independent old child keys; a raw OR of both old negatives is a
    # negative branch, conjoined with a large arbitrary new positive branch.
    hs=[P.encode((((0,0),),((0,1),))),
        P.encode((((0,1),),((0,0),))),small_atom(10+tr)]
    rows=[(0,1),(2,)];E={0,1};pad=10+3*tr
    F,widths=make_receipt(hs,rows,pad)
    assert any(all(i in E for i in row) for row in rows)
    for i in E:
        sk=Ed25519PrivateKey.generate();pk=sk.public_key()
        s=sk.sign(child_message(hs[i]));pk.verify(s,child_message(hs[i]))
        m=master_message(pk,bytes(hs[i]));tau=q.sign(m);q.public_key().verify(tau,m)
    for w in product((0,1),repeat=len(hs)+sum(widths)):
        assert not P.verify(F,P.mark(w));oldmask+=1
    oldmode+=1;oldraw+=len(F)
print(f'{oldmode} independently master-endorsed two-key actual old-core cut fixtures; {oldmask} exhaustive negative marked assignments; {oldraw} new raw bits')
