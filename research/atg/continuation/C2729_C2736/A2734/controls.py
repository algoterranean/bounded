"""Canonical fixed branch-tape and genuine post-guess native trace controls.
Toy deterministic core and literal proof-index NDTM are NOT full EF compiler."""
from pathlib import Path
import importlib.util,sys,itertools
C=Path(__file__).resolve().parents[2];DIR=Path(__file__).resolve().parent
sp=importlib.util.spec_from_file_location("a2694",C/"C2689_C2696/A2694/controls.py")
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
P=A.prev;Q=A.Q;N=A.N;raw=P.raw;frame=A.frame;unframe=A.unframe
def pad(b,z):
    assert len(z)<=b
    return bytes([1]*len(z)+[0]*(b-len(z)+1)+list(z)+[0]*(b-len(z)))
def decode(b,s):
    n=0
    while n<len(s) and s[n]==1:n+=1
    z=s[b+1:b+1+n]
    return z if len(s)==2*b+1 and n<=b and len(z)==n and pad(b,z)==s else None
nall=ngood=0
for b in range(5):
    vals=[]
    for s in itertools.product((0,1),repeat=2*b+1):
        s=bytes(s);nall+=1;z=decode(b,s)
        if z is not None:
            assert pad(b,z)==s;vals.append(z);ngood+=1
    assert len(vals)==2**(b+1)-1 and len(set(vals))==len(vals)
print('exact branch tapes exhaustive',nall,'canonical valid',ngood)
# Actual original native EF raw proof + threshold padding. Branch decoding
# pays actual proof bits, not only a selected fixture index.
sp2=importlib.util.spec_from_file_location("ef2538",C/"C2537_C2544/D2538/ef_signed.py")
E=importlib.util.module_from_spec(sp2);sys.modules[sp2.name]=E;sp2.loader.exec_module(E)
def threshold_raw(F,p):return raw(P.ordered_parse(F)+[[1,-1]]*(len(p)+1))
def proofcheck(p,F,c):
    try:return bool(E.check_ef(threshold_raw(F,p),c))
    except (ValueError,IndexError,TypeError,AssertionError):return False
def output(p,z,b):
    try:
        F,c=unframe(z)
        if len(c)<=b and proofcheck(p,F,c):return F
    except (ValueError,TypeError):pass
    return raw([[]])
real=0;rej=0;out=0
for F0 in [[[]],[[1],[-1]],[[2],[-2]]]:
    F=raw(F0);p=[1,0];H=threshold_raw(F,p)
    er=P.RUP(H).finish();assert A.check_er_native(H,er)
    c=bytes(E.convert(H,er));assert proofcheck(p,F,c)
    b=len(c)+2;s=pad(b,c)
    assert decode(b,s)==c and proofcheck(p,F,decode(b,s));real+=1
    assert output(p,frame([F,c]),b)==F;out+=1
    assert output(p,frame([F,c[:-1]]),b)==raw([[]]);rej+=1
    z=bytearray(s);z[-1]=1;assert decode(b,bytes(z)) is None;rej+=1
    assert not proofcheck(p,F,c[:-1]);rej+=1
print('actual EF proof branch replays',real,'functional UNSAT outputs',out,'actual malformed rejects',rej)
# Fixed small literal NDTM fixture, uses genuine checked native ER proof
# as index 1 for one particular contradiction. Every branch is exactly
# five bits; native transition graph has no STOP choice or loop.
F=raw([[1],[-1]]);proof=P.RUP(F).finish();assert A.check_er_native(F,proof)
b=2;target=pad(b,b'\x01');L=2*b+1
# Guess each of L bits at consecutive work cells, rewind, check target.
# States: guess 0..L-1, rewind L, verifier L+1..2L, terminal.
q=2*L+1
def options(st,a,w):
    x=w[0]
    def row(dest,write=x,move=1):
        return N.Row(dest,(write,)+tuple(w[1:])+(1,move,1,1,1,1))
    if st<L:return tuple(row(st+1,bit+1,2) for bit in (0,1))
    if st==L:
        # At blank beyond last bit; move left to scan backwards.
        return (row(L+1,move=0),)
    j=st-(L+1)
    if x!=target[-1-j]+1:return (row(q+1),)
    return (row(q if j+1==L else st+1,move=0),)
table=[options(st,a,w) for st in range(q) for a in range(4) for w in itertools.product(range(3),repeat=5)]
def snap(M):return M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,v) for i,v in t.items() if v)) for t in M.tapes)
def run(bits):
    picks=[0];M=N.Machine(F[:-1],5,q,lambda st,a,w:table[N.scan_index(st,a,w)][picks[0]])
    tr=[snap(M)];cs=[]
    while M.s<q:
        picks[0]=bits[M.s] if M.s<L else 0;cs.append(picks[0]);M.step();tr.append(snap(M))
    return tr,cs,M.s==q
def replay(tr,cs):
    picks=[0];M=N.Machine(F[:-1],5,q,lambda st,a,w:table[N.scan_index(st,a,w)][picks[0]])
    if tr[0]!=snap(M) or len(tr)!=len(cs)+1:return None
    for j,pick in enumerate(cs):
        if M.s>=q:return None
        opts=table[N.scan_index(M.s,N.read_input(M.F,M.h),tuple(t.get(h,0) for t,h in zip(M.tapes,M.head)))]
        if pick>=len(opts):return None
        picks[0]=pick;M.step()
        if tr[j+1]!=snap(M):return None
    return M.s==q if M.s>=q else None
yes=no=tamper=0
for s in itertools.product((0,1),repeat=L):
    tr,cs,ok=run(s);assert replay(tr,cs)==ok
    assert len(cs)<=2*L+1 and ok==(bytes(s)==target)
    yes+=ok;no+=not ok
    bad=list(tr);bad[-1]=tr[0];assert replay(bad,cs) is None;tamper+=1
print('actual finite native fixed-guess paths',yes+no,'accept',yes,'reject with terminal complete trace',no,
      'tamper rejects',tamper,'all guessed tapes paid',L)
# Cross-language actual unchanged historical PCM decisionCert: small
# literal core reads first explicit input bit (parameter presence test),
# not a complete EF verifier. One fixed native code, both actual verdicts.
def decision_table():
    q=2;rs=[]
    for st,a,w in itertools.product(range(q),range(4),itertools.product(range(3),repeat=5)):
        dst=1 if st==0 else (q if a==2 else q+1)
        rs.append(N.Row(dst,tuple(w)+(2 if st==0 else 1,1,1,1,1,1)))
    return bytes(N.serialize(rs,q,5))
E0=decision_table();q,rs=N.parse(E0,5)
def decision_cert(f):
    T=len(f)+2;M=N.Machine(f,5,q,lambda st,a,w:rs[N.scan_index(st,a,w)])
    a=bytearray()
    for j in range(q+2):a.extend(N.bits(j,N.width(q)))
    for i in range(T+1):
        a.extend(A.hot(q+2,M.s));a.extend(A.hot(len(f)+2,M.h))
        for h in M.head:a.extend(A.hot(T+1,h))
        for tape in M.tapes:
            for j in range(T+1):a.extend(N.bits(tape.get(j,0),2))
        if i<T and M.s<q:M.step()
    a.append(1)
    c=frame([[1]*T,[1],a,frame(A.rect(len(f)+2,T,1))])
    return c,M.s==q
for i,p in enumerate([b'',b'\x01']):
    f=raw([[]]);s=pad(len(p)+len(f)+2,b'')
    inp=frame([p,f,s])
    cert,v=decision_cert(inp[:-1]);assert v==bool(i)
    w=frame([s,cert])
    for name,data in [(f'p{i}.bits',p),(f'f{i}.bits',f),(f's{i}.bits',s),(f'record{i}.bits',w)]:
        (DIR/name).write_bytes(bytes(data))
    print('genuine original post-guess decision history case',i,'input bits',len(inp),'record bits',len(w),'verdict',v)
(DIR/'code.bits').write_bytes(E0)
