"""Actual marked CNF relative negative receipt, witness-only header map.
Small satisfiable anchor fixtures; no computational hardness empirical claim."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'));import outer as Q
sys.path.insert(0,str(C/'C2537_C2544/R2537'))
from native_prefix import parse_raw,encode_proof,check_er_native

def raw(F):return bytes(Q.mark(Q.N.encode_formula(F)))
def W(F):return max([i+1 for cl in F for i,b in cl]+[0])
def bits(x,t):return [(x>>i)&1 for i in range(t)]
def header(t,P):return [1]*t+[0]+[b for j in P for b in bits(j,t)]
def valid_layout(n,t,P):
    H=(n+1)*t+1
    return t>=1 and len(P)==n and len(set(P))==n and all(H<=j and j.bit_length()<=t for j in P)
def required(A,t,P):
    assert valid_layout(W(A),t,P)
    return [[(i,b)] for i,b in enumerate(header(t,P))]+[[(P[i],b) for i,b in cl] for cl in A]
def decode(A,w):
    # No input F, receipt, selected row, or position map is supplied.
    try:a=Q.unmark(w)
    except Exception:return None
    if not a:return None
    t=0
    while t<len(a) and a[t]:t+=1
    n=W(A);H=(n+1)*t+1
    if t==0 or H>len(a):return None
    P=[sum(a[t+1+i*t+j]<<j for j in range(t)) for i in range(n)]
    if not valid_layout(n,t,P) or any(j>=len(a) for j in P):return None
    b=Q.mark([a[j] for j in P])
    return b if Q.val(raw(A),b) else None

def family(Fs):
    z=[[]]
    for f in reversed(Fs):
        k=max(W(f),W(z));z=[[(k,1)]+cl for cl in f]+[[(k,0)]+cl for cl in z]+[[(k,1),(k,0)]]
    return z

def residual(Fs):return raw(Fs[0] if len(Fs)==1 else family(Fs))
def inject(Fs,j,a):
    if len(Fs)==1:return list(a)
    def go(Fs,j,a):
        k=max(W(Fs[0]),W(family(Fs[1:])))
        b=go(Fs[1:],j-1,a) if j else list(a)
        return b+[0]*(k-len(b))+[int(j!=0)]
    return go(Fs,j,a)

def negate_clause(C):return [[(i,1-b)] for i,b in C]
def signed(C):return frozenset((i+1 if b else -i-1) for i,b in C)
def derive_imp(F,C,z):
    # Nonliteral source has pairs C∨z and C∨¬z. Resolve the pair and then
    # the regenerated opposite-literal unit constraints to obtain empty.
    G=raw(F+negate_clause(C));db=parse_raw(G);seen={cl:i for i,cl in enumerate(db)}
    D=signed(C);p=z+1;i=seen[D|{p}];j=seen[D|{-p}];k=len(db)
    rec=[('s',i,j,p,sorted(D))]
    for l in sorted(D):
        D=D-{l};rec.append(('s',k,seen[frozenset({-l})],l,sorted(D)));k+=1
    r=encode_proof(rec,k);assert check_er_native(G,r);return r

def row_verify(A,F,cert):
    tag=cert[0]
    if tag=='unsat':return check_er_native(raw(F),cert[1])
    t,P,proofs=cert[1:]
    if (W(A)+1)*t+1>W(F) or any(j>=W(F) for j in P) or not valid_layout(W(A),t,P):return False
    req=required(A,t,P)
    if len(proofs)!=len(req):return False
    for C,p in zip(req,proofs):
        if p is None:
            if C not in F:return False
        elif not check_er_native(raw(F+negate_clause(C)),p):return False
    return True

def accept(A,R,items):return bool(items) and all(row_verify(A,F,c) for F,c in items) and residual([F for F,c in items])==R

def source(A,t,P,nonliteral):
    req=required(A,t,P);F=[];z=max(W(req),max(P)+1);zs=[]
    for cl in req:
        if nonliteral:
            F.extend([cl+[(z,1)],cl+[(z,0)]]);zs.append(z);z+=1
        else:F.append(cl)
    receipts=[derive_imp(F,c,z) for c,z in zip(req,zs)] if nonliteral else [None]*len(req)
    assert row_verify(A,F,('tag',t,P,receipts));return F,('tag',t,P,receipts)

def frame(L):return b''.join(bytes([1])*len(w)+bytes([0])+bytes(w) for w in L)+bytes([1])
def unframe(s):
    s=bytes(s);L=[];i=0
    if not s or s[-1]!=1 or any(b not in (0,1) for b in s):raise ValueError('frame')
    end=len(s)-1
    while i<end:
        j=i
        while j<end and s[j]==1:j+=1
        if j>=end:raise ValueError('length')
        n=j-i;i=j+1
        if i+n>end:raise ValueError('field')
        L.append(s[i:i+n]);i+=n
    return L

def num(x):return bytes(bits(x,max(1,x.bit_length())))
def readnum(s):
    x=sum(b<<i for i,b in enumerate(s))
    if num(x)!=s:raise ValueError('numeric canonicality')
    return x

def pack_receipt(items):
    L=[]
    for F,c in items:
        if c[0]=='unsat':cc=frame([bytes([0]),c[1]])
        else:
            _,t,P,ps=c;cc=frame([bytes([1]),num(t),frame([num(j) for j in P]),frame([b'' if p is None else bytes([1])+p for p in ps])])
        L.append(frame([raw(F),cc]))
    return frame(L)

def ordered_parse(F):
    a=Q.unmark(F)
    if a is None or len(a)%3:raise ValueError('raw marker')
    toks=[tuple(a[i:i+3]) for i in range(0,len(a),3)];j=0;out=[]
    while j<len(toks):
        if toks[j]!=(0,0,0):raise ValueError('open')
        j+=1;cl=[]
        while j<len(toks) and toks[j]!=(0,0,1):
            tok=toks[j];j+=1
            if tok not in ((0,1,0),(0,1,1)):raise ValueError('sign')
            b=int(tok==(0,1,0));k=j
            while j<len(toks) and toks[j]==(1,0,0):j+=1
            if j==k or j>=len(toks) or toks[j]!=(1,0,1):raise ValueError('name')
            cl.append((j-k-1,b));j+=1
        if j>=len(toks):raise ValueError('close')
        j+=1;out.append(cl)
    return out

def unpack_receipt(c):
    items=[]
    for row in unframe(c):
        F,cc=unframe(row);db=ordered_parse(F)
        # Decode preserving all literal order; regenerate exact original bytes.
        if raw(db)!=F:raise ValueError('raw')
        cert=unframe(cc)
        if cert[0]==bytes([0]):
            if len(cert)!=2:raise ValueError('unsat')
            z=('unsat',cert[1])
        elif cert[0]==bytes([1]):
            if len(cert)!=4:raise ValueError('tag')
            P=list(map(readnum,unframe(cert[2])));ps=unframe(cert[3])
            if any(q and q[0]!=1 for q in ps):raise ValueError('proof marker')
            z=('tag',readnum(cert[1]),P,[q[1:] if q else None for q in ps])
        else:raise ValueError('tag')
        items.append((db,z))
    return items

def actual_checker(A,R,c):
    try:return accept(A,R,unpack_receipt(c))
    except (ValueError,TypeError,IndexError,AssertionError):return False

if __name__=='__main__':
    A=[[(0,1),(1,0)],[(1,1),(2,1)]]
    # width3; header H=4t+1; offset maps deliberately noncontiguous and permuted.
    items=[source(A,5,[28,23,26],False),source(A,6,[55,31,48],True),source(A,7,[111,90,50],True)]
    assert all(C not in items[1][0] for C in required(A,6,[55,31,48]))
    assert accept(A,residual([f for f,c in items]),items)
    negative=[[(0,1)],[(0,0)]];g=raw(negative);p=encode_proof([('s',0,1,1,[])],2);assert check_er_native(g,p)
    mixed=items[:1]+[(negative,('unsat',p))]+items[1:];Fs=[f for f,c in mixed];R=residual(Fs)
    assert accept(A,R,mixed)
    packet=pack_receipt(mixed);assert actual_checker(A,R,packet)
    assert not actual_checker(A,R,packet[:-1]+bytes([0]))
    count=0;rawbits=proofbits=0
    for j,(F,c) in enumerate(mixed):
        if c[0]=='unsat':continue
        t,P,ps=c[1:];rawbits+=len(raw(F));proofbits+=sum(len(p) for p in ps if p is not None)
        for b in product((0,1),repeat=W(A)):
            if not Q.val(raw(A),Q.mark(b)):continue
            a=[0]*W(F);hh=header(t,P);a[:len(hh)]=hh
            for i,v in zip(P,b):a[i]=v
            assert Q.val(raw(F),Q.mark(a));assert decode(A,Q.mark(a))==Q.mark(b)
            lifted=Q.mark(inject(Fs,j,a));assert Q.val(R,lifted);assert decode(A,lifted)==Q.mark(b)
            count+=1
    F,c=items[1];tag,t,P,ps=c;bad=list(ps);bad[0]=None
    assert not row_verify(A,F,(tag,t,P,bad))
    bad=list(ps);bad[0]=bad[0][:-1]+bytes([1-bad[0][-1]]);assert not row_verify(A,F,(tag,t,P,bad))
    assert not row_verify(A,F,(tag,t,list(reversed(P)),ps))
    assert not accept(A,R[:-1]+bytes([1-R[-1]]),mixed)
    print('actual tagged SAT-positive components',len(items),'self-describing witness and whole residual controls',count,'raw bits',rawbits,'native implication proof bits',proofbits,'mixed literal residual',len(R),'five rejected corruptions','paid receipt bits',len(packet))
