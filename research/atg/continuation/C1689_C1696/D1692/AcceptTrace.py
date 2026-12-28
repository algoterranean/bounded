"""Actual finite nondeterministic native guess/verify fixture and clock checks."""
from pathlib import Path
import importlib.util,sys
from itertools import product
P=Path(__file__).resolve().parents[2]/"C1617_C1624"/"D1617"/"finite_replay.py"
sp=importlib.util.spec_from_file_location("nco1692",P)
Q=importlib.util.module_from_spec(sp);sys.modules[sp.name]=Q;sp.loader.exec_module(Q)
N,enc,mark,parse,verify=Q.N,Q.enc,Q.mark,Q.parse,Q.verify
D=enc((((0,0),),((0,1),)))
# Actual fixed pure Resolution proof for D. Toy physical verifier accepts
# the single-bit index for THIS proof only, not an arbitrary EF proof.
A=Q.A;cl=A.clauses_int(parse(D));pi=A.resprove(1,cl)
assert pi and all(row[0]=="r" for row in pi) and A.check_er(1,cl,pi)
r=D[:-1];k=5
# State0 advances from input origin; 1..len(r) read actual literal bits;
# EOF stage then choose arbitrary guess length; STOP leads to rewind,
# verify exactly one true bit, EOF, accept. Actual ternary tape alphabet.
eof=len(r)+1;guess=eof+1;rewind=guess+1;v1=rewind+1;v2=v1+1;q=v2+1
def row(s,a,w):
    x=w[0]
    def R(dst,b=x,im=1,wm=1):return N.Row(dst,(b,)+w[1:]+(im,)+(wm,)+(1,)*4)
    if s==0:return (R(1,im=2),)
    if 1<=s<=len(r):return (R(s+1,im=2) if a==r[s-1]+1 else R(q+1),)
    if s==eof:return (R(guess,wm=2) if a==3 else R(q+1),)
    if s==guess:
        assert x==0
        return (R(guess,1,wm=2),R(guess,2,wm=2),R(rewind,0,wm=0))
    if s==rewind:return (R(v1,wm=2) if x==0 else R(rewind,wm=0),)
    if s==v1:return (R(v2,wm=2) if x==2 else R(q+1),)
    if s==v2:return (R(q) if x==0 else R(q+1),)
    raise AssertionError
# Generate actual transition relation for all scanned tuples, complete
# arbitrary unreachable guess rows safely by reject when not blank.
def choices(s,a,w):
    if s==guess and w[0]!=0:
        return (N.Row(q+1,w+(1,)*6),)
    return row(s,a,w)
# Literal table of up to 3 rows, padding deterministic cases by repetition;
# finite relation, not the original deterministic serializer format.
table=tuple(choices(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5))
def snap(M):return (M.s,M.h,tuple(M.head),tuple(tuple(sorted((i,v) for i,v in t.items() if v)) for t in M.tapes))
def machine(F):
    pick=[0]
    def trans(s,a,w):return table[N.scan_index(s,a,w)][pick[0]]
    return N.Machine(F[:-1],5,q,trans),pick
def actual_run(F,bits):
    M,pick=machine(F);i=0;tr=[snap(M)];cs=[]
    while M.s<q:
        if M.s==guess:
            pick[0]=bits[i] if i<len(bits) else 2;i+=1
        else:pick[0]=0
        cs.append(pick[0]);M.step();tr.append(snap(M))
    return tr,cs
def check(F,tr,cs):
    if len(tr)!=len(cs)+1:return False
    M,pick=machine(F)
    if tr[0]!=snap(M):return False
    proof=[]
    for i,c in enumerate(cs):
        if M.s>=q:return False
        a=N.read_input(M.F,M.h);w=tuple(t.get(h,0) for t,h in zip(M.tapes,M.head))
        opts=table[N.scan_index(M.s,a,w)]
        if not 0<=c<len(opts):return False
        if M.s==guess and c!=2:proof.append(c)
        pick[0]=c;M.step()
        if tr[i+1]!=snap(M):return False
    if M.s!=q:return False
    return tuple(proof)
def capped(b,L,d):
    x=1
    for _ in range(d):x=min(L,b*x)
    return x
def powle(L,N,d):return d>0 and (L==0 or d>=L.bit_length() or capped(N+2,L,d)==L)
def clock(N,t,d):
    assert t>0 and powle(t,N,d)
    vs=[capped(N+2,t,j) for j in range(d+1)]
    assert vs[0]==1 and vs[-1]==t
    return vs
tests=accepted=tamper=0
for F in (D,enc((((0,0),(0,1)),))):
    for n in range(5):
        for bits in product((0,1),repeat=n):
            tr,cs=actual_run(F,bits);got=check(F,tr,cs)
            ok=F==D and bits==(1,)
            assert (got is not False)==ok;tests+=1
            if ok:
                assert got==(1,) and A.check_er(1,cl,pi);accepted+=1
                t=len(cs);d=t.bit_length();vs=clock(len(F)-1,t,d)
                assert len(vs)==d+1
                bad=tr[:];bad[-1]=tr[0];assert check(F,bad,cs) is False;tamper+=1
arith=0
for b in range(2,8):
    for L in range(1,40):
        for d in range(1,7):
            assert powle(L,b-2,d)==(L<=b**d)
            # Fixed square polynomial slack in b,L,explicit code C.
            C=11;Y=(b+L+C)**2
            if powle(L,b-2,d):assert powle(Y,b-2,6*(d+C.bit_length()+1))
            arith+=1
print(dict(actual_relation_states=q,actual_transition_rows=sum(map(len,table)),
           genuine_nondet_paths=tests,accepted_paths=accepted,tamper_rejected=tamper,
           actual_resolution_rows=len(pi),capped_slack_controls=arith))
