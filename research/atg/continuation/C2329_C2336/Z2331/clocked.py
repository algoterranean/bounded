"""Literal historical five-tape length-only clock + synchronous source simulation."""
from pathlib import Path
from itertools import product
import sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
NO='N'
def exact_T(m,k):
    assert k>=1 and m>=0
    L=1;T=3
    for _ in range(k):
        T+=3*m*L+4*m+4;L*=m
    return T+L+1

def compile_clock(k,src_names,src_step):
    assert k>=1
    states=[('init',i) for i in range(3)]
    states += [('phase',j,p) for j in range(k) for p in ('start','loop','copy','rewsrc','rewdest','rewinput')]
    states += [('sim',s) for s in src_names]+[('idle',0),('idle',1)]
    ids={s:i for i,s in enumerate(states)};q=len(states)
    assert len(ids)==q
    clock=k%2;spare=1-clock
    def descend(s,a,w):
        writes=list(w);moves=[1]*5;inp=1
        def result(dst):return dst,tuple(writes)+(inp,)+tuple(moves)
        if s[0]=='init':
            i=s[1]
            if i==0:writes[0]=writes[1]=2;moves[0]=moves[1]=2;dst=('init',1)
            elif i==1:writes[0]=1;moves[0]=2;dst=('init',2)
            else:writes[0]=2;moves[0]=0;dst=('phase',0,'start')
            return result(dst)
        if s[0]=='phase':
            _,j,p=s;src=j%2;dest=1-src
            def ph(p):return ('phase',j,p)
            if p=='start':inp=2;return result(ph('loop'))
            if p=='loop':
                if a in (1,2):return result(ph('copy'))
                if a==3:writes[dest]=2;moves[dest]=0;inp=0;return result(ph('rewdest'))
                return result(NO)
            if p=='copy':
                if w[src]==1:writes[dest]=1;moves[src]=moves[dest]=2;return result(s)
                if w[src]==2:moves[src]=0;return result(ph('rewsrc'))
                return result(NO)
            if p=='rewsrc':
                if w[src]==1:moves[src]=0;return result(s)
                if w[src]==2:moves[src]=2;inp=2;return result(ph('loop'))
                return result(NO)
            if p=='rewdest':
                if w[dest]==1:moves[dest]=0;return result(s)
                if w[dest]==2:moves[dest]=2;return result(ph('rewinput'))
                return result(NO)
            if p=='rewinput':
                if a in (1,2):inp=0;return result(s)
                if a==0:return result(('phase',j+1,'start') if j+1<k else ('sim',src_names[0]))
                return result(NO)
        # One physical transition per source step; clock end always NO
        # with one language bit in spare preparation tape at cell 1.
        if w[clock]==2:
            bit=s[1] if s[0]=='idle' else 0
            writes[spare]=1+bit
            return result(NO)
        if w[clock]!=1:return result(NO)
        moves[clock]=2
        if s[0]=='idle':return result(s)
        d,x,inp,mv=src_step(s[1],a,w[2:])
        writes[2:]=x;moves[2:]=mv
        return result(('idle',int(d)) if isinstance(d,bool) else ('sim',d))
    rows=[]
    for s in states:
        for a in range(4):
            for w in product(range(3),repeat=5):
                d,act=descend(s,a,w)
                rows.append(N.Row(q+1 if d==NO else ids[d],act))
    rows=tuple(rows);E=N.serialize(rows,q,5);ep=N.parse(E,5);assert ep==(q,rows)
    # A polynomial exact T (clock proof in NOTE); this degree generous.
    u=Q.mark((1,)*(k+8))
    return E,ep,u,spare

def simulate(E,ep,u,spare,raw,k,full):
    q,rs=ep;F=Q.mark(raw);m=len(raw);T=exact_T(m,k)
    M=N.Machine(raw,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    rows=[P.snap(M)] if full else None
    while M.s<q:
        M.step()
        if rows is not None:rows.append(P.snap(M))
        assert M.t<=T
    assert M.t==T and M.s==q+1 and T<=(m+2)**len(Q.unmark(u))
    assert M.head[spare]==1
    v=M.tapes[spare][1];assert v in (1,2)
    if not full:return v-1,None,T
    z=Q.packet(P.build(E,raw,rows,len(Q.unmark(u))))
    assert Q.qcheck(E,u,F,bytearray(),z,ep)
    # Compute exact payload bit index without reading final physical row.
    b=N.width(q);L=P.shape(q,m,T)
    R=q+2+m+2+15*(T+1)
    ti=(q+2)*b+T*R+(q+2+m+2)+5*(T+1)+spare*2*(T+1)+2
    # prior 2 frames: binary elapsed and one NO bit
    zi=2*T.bit_length()+1+3+L+1+ti
    assert zi<len(z) and z[zi]==v-1
    c=Q.decode(E,F,u,z,ep);assert c and c.trace[ti]==v-1
    return v-1,z,T

def setup_row(m,k,t):
    """Compact actual prep row, m>=2. Returns (named state,input head,heads,
    two tape interval descriptors), or None if after end of prep.
    Tape descriptor (fresh ones count, old interval length or None, end written)
    never allocates a single unary clock word.
    """
    assert m>=2 and t>=0
    if t==0:return ('init',0),0,(0,0,0,0,0),((0,None,False),(0,None,False)),False
    if t==1:return ('init',1),0,(1,1,0,0,0),((0,None,False),(0,None,False)),True
    if t==2:return ('init',2),0,(2,1,0,0,0),((1,None,False),(0,None,False)),True
    t-=3;L=1
    for j in range(k):
        S=3*m*L+4*m+4
        if t>=S:t-=S;L*=m;continue
        src=j%2;dest=1-src;old=None if j==0 else m**(j-1)
        H=[1,1,0,0,0];written=0;end=False
        if t==0:state='start';inp=0
        else:
            z=t-1;D=2*L+3
            if z<m*D:
                b,u=divmod(z,D);inp=b+1;written=b*L
                H[dest]=written+1
                if u==0:state='loop'
                elif u<=L+1:
                    state='copy';H[src]=u;written+=u-1;H[dest]=written+1
                else:
                    state='rewsrc';H[src]=L-(u-(L+2));written+=L;H[dest]=written+1
            elif z==m*D:
                state='loop';inp=m+1;written=m*L;H[dest]=written+1
            else:
                written=m*L;end=True;v=z-m*D-1
                if v<=written:
                    state='rewdest';inp=m;H[dest]=written-v
                else:
                    state='rewinput';inp=m-(v-written-1);H[dest]=1
        tapes=[None,None];tapes[src]=(L,None,True);tapes[dest]=(written,old,end)
        return ('phase',j,state),inp,tuple(H),tuple(tapes),True
    if t==0:
        clock=k%2;spare=1-clock;tt=[None,None]
        tt[clock]=(m**k,None,True);tt[spare]=(m**(k-1),None,True)
        return ('sim',None),0,(1,1,0,0,0),tuple(tt),True
    return None

def setup_cell(desc,pos,origin=True):
    if pos==0:return 2 if origin else 0
    w,old,end=desc
    if pos<=w:return 1
    if end and pos==w+1:return 2
    if old is not None:
        if pos<=old:return 1
        if pos==old+1:return 2
    return 0
