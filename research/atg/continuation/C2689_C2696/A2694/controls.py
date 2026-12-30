"""Full raw paid indexed guard with historical native search trace codec.
Native actual source is a complete DP eliminant (not anchored conjunction).
Fixture hard anchor easy; no empirical hardness claim."""
from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
import importlib.util
spec=importlib.util.spec_from_file_location("prev2686", C/"C2681_C2688/A2686/controls.py")
prev=importlib.util.module_from_spec(spec);sys.modules[spec.name]=prev;spec.loader.exec_module(prev)
N,Q=prev.N,prev.Q
raw=prev.raw
# Exact historical ConePack: pairEncode adds a trailing physical marker
# on EVERY nested cons, not a single marker for the whole flat tuple.
def frame(L):
    out=bytearray()
    for w in L:out.extend(b'\x01'*len(w));out.append(0);out.extend(w)
    out.extend(b'\x01'*(len(L)+1));return bytes(out)
def unframe(w):
    w=bytes(w);i=0;end=len(w);L=[]
    if any(b not in (0,1) for b in w):raise ValueError('nonbit')
    while end-i>1:
        if w[end-1]!=1:raise ValueError('nested marker')
        end-=1;j=i
        while j<end and w[j]==1:j+=1
        if j>=end:raise ValueError('header')
        n=j-i;i=j+1
        if i+n>end:raise ValueError('field')
        L.append(w[i:i+n]);i+=n
    if end-i!=1 or w[i]!=1:raise ValueError('empty tail marker')
    return L
# Reuse previous interpreter/circuit exactly with corrected literal input
# framing (three extra per-field/empty markers beyond the witness marker).
import inspect
prev.frame=frame;prev.unframe=unframe
code=inspect.getsource(prev.machine)
code=code.replace('+[C.one]+[C.one]','+[C.one]*4')
code=code.replace('for stage in range(T):','for stage in range(T):\n        if states[q]==C.one or states[q+1]==C.one:break')
exec(compile(code,'corrected_conepack_machine','exec'),prev.__dict__)
check_er_native=prev.check_er_native
hist,trace=prev.history,prev.trace
word_at,word_code,routine_at=prev.word_at,prev.word_code,prev.routine_at
num=lambda x:prev.le(x,max(1,x.bit_length()))

def readnum(w):
    if not w:raise ValueError('num')
    n=sum(b<<i for i,b in enumerate(w))
    if list(w)!=num(n):raise ValueError('canonical num')
    return n

def hot(n,k):
    if not 0<=k<n:raise ValueError('hot')
    w=bytearray(n);w[k]=1;return w

def unhot(w):
    if sum(w)!=1:raise ValueError('hot')
    return w.index(1)

def rect(base,T,d):
    # PCMClocked.exactClock uses ClockRecord.rectangle base (T+1) d.
    v=1;cols=T+2;R=[hot(cols,v)]
    for _ in range(d):v=min(T+1,base*v);R.append(hot(cols,v))
    return R

def packtrace(E,f,T,rows):
    q,_=N.parse(E,2);n=len(f);a=bytearray()
    for k in range(q+2):a.extend(N.bits(k,N.width(q)))
    for st,h,hs,cs,o in rows:
        a.extend(hot(q+2,st));a.extend(hot(n+2,h))
        for z in hs:a.extend(hot(T+1,z))
        for c in cs:
            for z in c:a.extend(N.bits(z,2))
        a.extend(hot(T+1,len(o)));a.extend(o);a.extend([0]*(T+1-len(o)))
    a.append(1);return a

def unpacktrace(E,f,T,w):
    q,_=N.parse(E,2);n=len(f);w=bytes(w)
    stride=q+2+n+2+8*(T+1);rank=(q+2)*N.width(q)
    if len(w)!=rank+(T+1)*stride+1 or w[-1]!=1 or any(b not in (0,1) for b in w):raise ValueError('trace width')
    j=0
    def take(n):
        nonlocal j
        a=w[j:j+n];j+=n;return a
    for x in range(q+2):
        if take(N.width(q))!=bytes(N.bits(x,N.width(q))):raise ValueError('rank')
    rows=[]
    for _ in range(T+1):
        st=unhot(take(q+2));h=unhot(take(n+2));hs=tuple(unhot(take(T+1)) for _ in range(2));cs=[]
        for i in range(2):
            a=take(2*(T+1));c=tuple(2*a[j]+a[j+1] for j in range(0,len(a),2))
            if any(z>=3 for z in c):raise ValueError('trit')
            cs.append(c)
        k=unhot(take(T+1));a=take(T+1)
        if any(a[k:]):raise ValueError('output padding')
        rows.append((st,h,hs,tuple(cs),tuple(a[:k])))
    if j!=len(w)-1:raise ValueError('trace tail')
    return rows

def cert(E,d,f):
    if N.parse(E,2) is None:return bytes(frame([[],[],[],frame([])]))
    T=(len(f)+2)**d;rows=trace(E,f,T)
    return bytes(frame([[1]*T,[1]*d,packtrace(E,f,T,rows),frame(rect(len(f)+2,T,d))]))

def checkcert(E,d,f,wire):
    # Canonical raw outer framing. Internals exact native Cert fields.
    t,D,w,c=unframe(wire)
    if N.parse(E,2) is None:
        if t or D or w or unframe(c):raise ValueError('dummy')
        return []  # actual malformed-code searchCert default
    T=len(t)
    if t!=bytes([1])*T or D!=bytes([1])*d or not prev.paid_power(len(f)+2,d,T):raise ValueError('clock cap')
    R=unframe(c)
    if len(R)!=d+1 or any(len(r)!=T+2 for r in R):raise ValueError('clock dimensions')
    if list(map(bytes,R))!=list(map(bytes,rect(len(f)+2,T,d))):raise ValueError('clock rectangle')
    Z=unpacktrace(E,f,T,w)
    out=hist(E,f,d,t,Z)
    if out is None:raise ValueError('bad actual transition')
    return out

def paired_recipe_at(j):
    # Effective surjective enumeration of (actual historical native search
    # routine, vector fixed exterior numeric advice exponents).
    try:
        r,ws=unframe(word_at(j));E,dw=unframe(r)
        return bytes(E),len(dw)+1,[len(w)+1 for w in unframe(ws)]
    except (ValueError,TypeError):return b'',1,[]

def code_recipe(E,d,es):return word_code(frame([frame([E,[1]*(d-1)]),frame([[1]*(e-1) for e in es])]))

def h_input(m,a):return frame([[1]*m,frame([num(x) for x in a])])
def d_input(m,w):return frame([[1]*m,w])

def menu(m,es,paid_count):
    # Exact canonical product checked before any tuple enumeration. Huge
    # variable exterior powers, malformed counts, zero menus rejected.
    if paid_count<1:raise ValueError('empty menu')
    bases=[];size=1;cap=paid_count+1
    for e in es:
        v=1
        for _ in range(e):v=min(cap,v*(m+2))
        b=v+1;size=min(cap,size*b)
        if size>paid_count:raise ValueError('unpaid advice')
        bases.append(b)
    if size!=paid_count:raise ValueError('incomplete advice')
    return product(*(range(b) for b in bases))

def full_receipt(m,i,F,decoder_at,recipe_at,anchor_at,p):
    E,d=decoder_at(i);anchors=anchor_at(m);T=(len(prev.inp(m,[0]*prev.width(F)))+2)**d
    stages=[]
    for j in range(i+1):
        h,e,es=recipe_at(j);rs=[]
        for a in product(*(range((m+2)**e+1) for e in es)):
            f=h_input(m,a);hc=cert(h,e,f);w=checkcert(h,e,f,hc);g=d_input(m,w);dc=cert(E,d,g)
            # Actual histories supplied; checker independently validates.
            rs.append(frame([hc,dc]))
        stages.append(frame(rs))
    return bytes(frame([num(i),[1]*T,p,frame(stages)]))

def actual_guarded(m,Fraw,packet,decoder_at,recipe_at,anchor_at):
    # All dispatch functions fixed once as checker design, not receipt fields.
    try:
        ix,clock,p,packed=unframe(packet);i=readnum(ix);stages=unframe(packed)
        if len(stages)!=i+1:return False
        E,d=decoder_at(i);anchors=anchor_at(m)
        if not anchors or any(x not in (0,1) for x in E):return False
        F=prev.ordered_parse(Fraw)
        if raw(F)!=Fraw:return False
        # Check the complete physically paid prefix before accepting ER.
        for j,stage in enumerate(stages):
            h,e,es=recipe_at(j);rs=unframe(stage)
            for a,row in zip(menu(m,es,len(rs)),rs):
                hc,dc=unframe(row);f=h_input(m,a);w=checkcert(h,e,f,hc);g=d_input(m,w);o=checkcert(E,d,g,dc)
                if prev.out_valid(o,anchors):return False
        return prev.verify(F,E,m,d,clock,anchors,bytes(p))
    except (ValueError,IndexError,TypeError,AssertionError):return False

def backsub_table(m,n):
    # Actual output of x3=x1 reconstruction from DP eliminant (-x1 or x2).
    # Physical input seek, store x1 trit, advance to x2, emit 1,x1,x2,x1.
    target=2*m+1+n+2+1;q=target+5;rs=[]
    for s,a,b,c in product(range(q),range(4),range(3),range(3)):
        dst=s+1;im=1;emit=0;wb=b
        if s<target:im=2
        elif s==target:wb=2 if a==2 else 1;im=2
        elif s==target+1:emit=2
        elif s==target+2:emit=1+(b==2)
        elif s==target+3:emit=1+(a==2)
        else:emit=1+(b==2)
        rs.append(N.Row(dst,(wb,c,im,1,1,emit)))
    return bytes(N.serialize(rs,q,2))

def c_sat_bad(C,G):return Q.val(G,Q.mark(C.extension([])))

if __name__=='__main__':
    m=1;A=[[-1,3],[-3,2]];F=[[-1,2]] # actual complete DP root elimination
    A_at=lambda m:{1:A};E=backsub_table(m,2)
    H0=prev.constant_table([1,0,1]);H1=prev.constant_table([1,0,1]);Hbad=prev.constant_table([0,0,1])
    # Fixed finite explicit preludes then full actual historical enumerations.
    # This makes testable small indices; arbitrary candidates still appear
    # in the infinite tail. Nothing in receipt may choose these functions.
    def D(i):return (E,1) if i<2 else routine_at(i-2)
    def H(j):return (H0,1,[1]) if j==0 else (H1,2,[]) if j==1 else paired_recipe_at(j-2)
    def Hb(j):return (Hbad,1,[1]) if j==0 else H(j)
    i=1;d=D(i)[1];T=(len(prev.inp(m,[0,0]))+2)**d
    cc,G,*_=prev.bad(F,E,m,d,[1]*T,A_at(m));P=prev.RUP(G);P.split((),[1,2]);p=P.finish();assert check_er_native(G,p)
    print('canonical corrected bad query compiled, bits',len(G),'clock',T,flush=True)
    for w in product((0,1),repeat=2):
        out=prev.actual(E,m,w,T);assert out==[1,w[0],w[1],w[0]]
        assert bool(Q.val(G,Q.mark(cc.extension(w))))==bool(prev.sat(F,w) and not prev.out_valid(out,A_at(m)))
    packet=full_receipt(m,i,F,D,H,A_at,p);print('packed complete prefix bits',len(packet),flush=True);assert actual_guarded(m,raw(F),packet,D,H,A_at)
    bad=full_receipt(m,i,F,D,Hb,A_at,p);assert not actual_guarded(m,raw(F),bad,D,Hb,A_at)
    ix,clock,pr,stages=unframe(packet);st=unframe(stages)
    assert not actual_guarded(m,raw(F),frame([ix,clock,pr,frame(st[:-1])]),D,H,A_at)
    rs=unframe(st[0]);assert len(rs)==4
    assert not actual_guarded(m,raw(F),frame([ix,clock,pr,frame([frame(rs[:-1]),st[1]])]),D,H,A_at)
    assert not actual_guarded(m,raw(F),frame([ix,clock[:-1],pr,stages]),D,H,A_at)
    hc,dc=unframe(rs[0]);time,deg,w,clk=unframe(dc);w=bytearray(w);w[-1]=0
    tamper=frame([hc,frame([time,deg,w,clk])]);badrs=list(rs);badrs[0]=tamper
    assert not actual_guarded(m,raw(F),frame([ix,clock,pr,frame([frame(badrs),st[1]])]),D,H,A_at)
    # Additional actual clock rectangle tamper.
    hc,dc=unframe(rs[0]);time,deg,w,clk=unframe(dc);cr=unframe(clk);cr[-1]=bytearray(cr[-1]);cr[-1][0]^=1
    badrs[0]=frame([hc,frame([time,deg,w,frame(cr)])]);assert not actual_guarded(m,raw(F),frame([ix,clock,pr,frame([frame(badrs),st[1]])]),D,H,A_at)
    print('genuine DP eliminant source width',prev.width(F),'anchor width',prev.width(A),'literal bad bits',len(G),'native ER bits',len(p),'decoder degree',d,'clock',T,'second recipe degree',2,'full paid guard bits',len(packet))
    print('two indexed recipes, five actual advice executions, ten actual full native history certificates, 4 genuine decoder comparisons; real conflicting witness guard rejected; five omitted/tampered/unpaid guard rejects')
    for j in range(20):assert paired_recipe_at(j)==(b'',1,[])
    for es in ([],[1],[1,2]):assert paired_recipe_at(code_recipe(H0,1,es))==(H0,1,es)
    print('actual paired routine ordinal default and roundtrip checks',23)
    # Variable decoder exponent independently exercised on paid constant
    # program; full indexed guard has a degree-two adversary recipe.
    CE=prev.constant_table([1,1]);F0=[];A0={1:[[1]]};CT=(len(prev.inp(0,[]))+2)**2
    C0,G0,*_=prev.bad(F0,CE,0,2,[1]*CT,A0);assert not c_sat_bad(C0,G0)
    print('variable-degree decoder exact paid clock',CT,'bad raw bits',len(G0))
