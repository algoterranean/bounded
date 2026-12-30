"""Exact R3105 recognized chain prelude snapshot by bounded jump arithmetic.
No raw word or trace materialization; truth-table sign bits may use zero table.
"""
def N(k):return 27+12*k*k+156*k
def P(k):return 99+17*k*k+201*k
def gate_start(z): # z>=2
    k=z-2
    return 36+17*k*k+200*k
def gate_raw_before(z):return N(z-2)
def find_last(lo,hi,pred):
    while lo<hi:
        m=(lo+hi+1)//2
        if pred(m):lo=m
        else:hi=m-1
    return lo
def rawsym(C,b,k,head):
    if head==0:return 0
    if head>N(k):return 3
    i=head-1
    if i<27:return C.CORE[b][i]+1
    z=find_last(2,k+1,lambda z:gate_raw_before(z)<=i)
    offset=i-gate_raw_before(z)
    row,within=divmod(offset,6*z+30)
    assert 0<=row<4
    token,j=divmod(within,3)
    if token<5:v=(0,2+row//2,4,5,2+row%2)[token]
    elif token<5+z:v=4
    elif token==5+z:v=5
    elif token==6+z:v=3 # table=0 representative, variable sign bit ignored
    elif token<8+2*z:v=4
    elif token==8+2*z:v=5
    elif token==9+2*z:v=1
    else:raise AssertionError((token,z))
    return 1+((v>>(2-j))&1)

def snapshot(C,idx,handoff,b,k,t):
    assert 0<=t<=P(k)
    K=(1,)+C.CORE[b]
    if t<36:
        now=0;s=C.START;raw=0;oh=0;ch=0;out=0;cnt=0
    else:
        # Locate containing gate by monotone quadratic elapsed prefix.
        z=find_last(2,k+2,lambda z:gate_start(z)<=t)
        now=gate_start(z);s=C.go_row(b,0);raw=gate_raw_before(z)+1
        oh=ch=1;out=0;cnt=z+1
    jumps=ordinary=0
    while now<t:
        rem=t-now;op=s[0]
        # Consecutive complete unary token4 strokes, exactly three
        # transitions with the same control state and one counter move.
        if op=='run' and s[-1]==0:
            kind=s[-2];lim=cnt-1 if kind=='prev' else cnt
            j=min(rem//3,max(0,lim-ch+1))
            if j:
                raw+=3*j;ch+=j;now+=3*j;jumps+=1;continue
        if op=='rew' and 1<=ch<=cnt:
            j=min(rem,ch);ch-=j;now+=j;jumps+=1;continue
        if op in ('inc','clear') and 1<=ch<=cnt:
            j=min(rem,cnt-ch+1);ch+=j;now+=j;jumps+=1;continue
        a=rawsym(C,b,k,raw)
        o=K[oh-1]+1 if 1<=oh<=out else 0
        c=2 if 1<=ch<=cnt else 0
        tstate,(rm,ow,om,cw,cm)=C.step(s,a,o,c)
        if ow is not None and ow:
            assert oh==out+1 and ow==K[oh-1]+1
            out+=1
        if cw==2 and c==0:
            assert ch==cnt+1;cnt+=1
        raw=max(0,min(N(k)+1,raw+rm-1))
        oh=max(0,oh+om-1);ch=max(0,ch+cm-1)
        now+=1;ordinary+=1;s=tstate
    assert ordinary<=250 and jumps<=40,(ordinary,jumps)
    state=handoff if s==C.HANDOFF else idx[s]
    # compact snapshot: output prefix & counter length, no tape expansion
    return state,raw,oh,ch,out,cnt,ordinary,jumps

def trace_cell(C,idx,handoff,q,bwidth,b,k,T,j):
    n=N(k);header=(q+2)*bwidth;rl=q+2+n+2+15*(T+1)
    # prelude row only; arbitrary router row needs a separate paid summary
    if j<header:
        x,a=divmod(j,bwidth);return (x>>(bwidth-1-a))&1
    t,col=divmod(j-header,rl)
    assert t<=P(k)
    s,h,oh,ch,out,cnt,_,_=snapshot(C,idx,handoff,b,k,t)
    if col<q+2:return int(col==s)
    col-=q+2
    if col<n+2:return int(col==h)
    col-=n+2
    headspan=5*(T+1)
    if col<headspan:
        tape,jj=divmod(col,T+1)
        return int(jj==(oh,ch,0,0,0)[tape])
    col-=headspan
    tape,pos=divmod(col,2*(T+1));cell,bit=divmod(pos,2)
    K=(1,)+C.CORE[b]
    v=(K[cell-1]+1 if tape==0 and 1<=cell<=out else
       2 if tape==1 and 1<=cell<=cnt else 0)
    return (v>>(1-bit))&1
