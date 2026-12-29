from pathlib import Path
import importlib.util,sys,itertools,random,math
path=Path(__file__).resolve().parents[2]/'C1505_C1512/A1510/closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
raw=importlib.util.module_from_spec(sp);sys.modules[sp.name]=raw;sp.loader.exec_module(raw)
rng=random.Random(2005)
def make(C):
    C=tuple(tuple(c) for c in C);F=raw.encode(C);assert raw.parse(F)==C;return F
def A(n):return itertools.product((0,1),repeat=n)
def bits(i,k):return tuple((i>>(k-1-j))&1 for j in range(k))
def num(x):return int(''.join(map(str,x)),2) if x else 0
def val(F,w):return all(any(w[i]==b for i,b in c) for c in raw.parse(F))
def unsat(F,n):return not any(val(F,w) for w in A(n))
def excludes(w):return tuple((j,1-b) for j,b in enumerate(w))
# Diagnostic finite verifier: formula id f (2 bits), proof tag c (2 bits),
# raw assignment bits w (2 bits), deterministic acceptance relation.
def bad(Fs,accept,m):
    C=[]
    for row in A(6):
        f=num(row[:2]);c=num(row[2:4]);w=row[4:]
        valid=m>=2 and accept[f][c] and val(Fs[f],w)
        if not valid:C.append(excludes(row))
    return make(C)
def U(F,proof):
    # diagnostic exhaustive short checker (on this fixed tiny raw formula only)
    return proof==b'checked exhaustive diagnostic' and unsat(F,6)
def wrapper(Fs,accept,f,c,m,record,proof):
    if m<2 or not accept[f][c]:return False
    B=bad(Fs,accept,m)
    return B==record and U(B,proof)
fixtures=proofs=reject=checked=lift=mask=0
for _ in range(40):
    Fs=[]
    for j in range(4):
        C=[((0,0),(0,1)),((1,0),(1,1))]
        if j<2:C+=[((0,0),),((0,1),)]
        else:C+=[tuple((rng.randrange(2),rng.randrange(2)) for _ in range(2))]
        Fs.append(make(C))
    accept=[[unsat(F,2) and c==0 for c in range(4)] for F in Fs]
    B=bad(Fs,accept,2);proof=b'checked exhaustive diagnostic';assert U(B,proof)
    for f in range(4):
        for c in range(4):
            result=wrapper(Fs,accept,f,c,2,B,proof);checked+=1
            if result:assert unsat(Fs[f],2);proofs+=1
    # Any proof claiming validity of a malformed reflection record must fail.
    changed=make(raw.parse(B)+(((0,0),(0,1)),))
    assert not wrapper(Fs,accept,0,0,2,changed,proof);reject+=1
    assert not wrapper(Fs,accept,0,0,1,B,proof);reject+=1
    # Unsound advertised verifier accepting genuinely positive formula 2.
    assert not unsat(Fs[2],2)
    wrong=[row.copy() for row in accept];wrong[2][0]=True
    C=bad(Fs,wrong,2)
    for w in A(2):
        if val(Fs[2],w):
            x=bits(2,2)+bits(0,2)+w
            assert val(C,x);lift+=1
    assert not U(C,proof) and not wrapper(Fs,wrong,2,0,2,C,proof);reject+=1
    fixtures+=1
for a in range(1,5):
 S=lambda n:n%3==1 and n>=7
 encoded={(n+2)**a for n in range(8,100) if S(n)}
 for n in range(8,100):
    m=(n+2)**a
    assert (m in encoded)==S(n);mask+=1
print(f'{fixtures} actual diagnostic reflection fixtures, {checked} wrapper tag checks, {proofs} valid standard-negative receipts, {reject} altered/underpaid/unsound receipt rejects')
print(f'{lift} exact positive counterexample lifts, {mask} polynomial mask reparameterization checks')
print('Tiny truth-table compiler is diagnostic only, not full ordinary universal machine history or proof of MIRF/IO-US.')
