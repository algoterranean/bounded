"""Actual literal five-work-tape canonical CNF transducer.
Input unmarked raw F (historical N.Machine); output tape4 cells 1/2
encoding raw result, host only reads actual terminal tape. Tapes0..3
physical bitsets with a sentinel at each end. T1 reused as rank tally.
No host sort, parser, SAT oracle, or transformation in native execution.
"""
from pathlib import Path
import importlib.util,sys,itertools,random,functools
base=Path(__file__).resolve().parents[2]
p=base/'C1201/native_wrapper1130.py'
sp=importlib.util.spec_from_file_location('native_wrapper1130',p);N=importlib.util.module_from_spec(sp);sys.modules[sp.name]=N;sp.loader.exec_module(N)
YES='YES';NO='NO';ALL=(0,1,2,3)
SCANS=tuple(itertools.product(range(4),itertools.product(range(3),repeat=5)))
def tok(a):return tuple((a>>i)&1 for i in (2,1,0))
def emit(bs,nxt):return nxt if not bs else ('emit',tuple(bs),nxt)
def rew(ts,nxt):return nxt if not ts else ('rew_begin',tuple(ts),nxt)
def R(mode,prev,best,args=()):return ('read',mode,prev,best,args,0,0)
def irew(nxt):return ('irew',nxt)
def pair_scan(prev,best):return ('class_neg',prev,best,False)
def clear(t,nxt):return rew((t,),('clear',t,nxt))
def start_pass(prev):return irew(R('outside',prev,False))
def canonical_step(st,a,w):
    tag,*v=st;wr=list(w);mv=[1]*5
    def r(nxt,im=1,write=(),moves=()):
        for j,x in write:wr[j]=x
        for j,x in moves:mv[j]=x
        return nxt,tuple(wr)+(im,*mv)
    # Initialize four equal length even bitsets. One left marker, 2n+2
    # zero cells, one right marker. No special end marker in data cells.
    if tag=='start':return r(('alloc',),2,tuple((j,2) for j in ALL),tuple((j,2) for j in ALL))
    if tag=='alloc':
        if a in (1,2):return r(('alloc2',),1,moves=tuple((j,2) for j in ALL))
        if a==3:return r(('alloc_end2',),1,moves=tuple((j,2) for j in ALL))
        return r(NO)
    if tag=='alloc2':return r(('alloc',),2,moves=tuple((j,2) for j in ALL))
    if tag=='alloc_end2':return r(('seal',),1,moves=tuple((j,2) for j in ALL))
    if tag=='seal':return r(rew(ALL,start_pass(False)),write=tuple((j,2) for j in ALL))
    if tag=='irew':return r(v[0],2) if a==0 else r(st,0)
    if tag=='rew_begin':
        ts,nxt=v;return r(('rew_scan',ts,nxt),moves=((ts[0],0),))
    if tag=='rew_scan':
        ts,nxt=v;t=ts[0]
        if w[t]==2:return r(rew(ts[1:],nxt),moves=((t,2),))
        return r(st,moves=((t,0),))
    if tag=='emit':
        bs,nxt=v;return r(emit(bs[1:],nxt),write=((4,bs[0]+1),),moves=((4,2),))
    if tag=='clear':
        t,nxt=v
        return r(rew((t,),nxt)) if w[t]==2 else r(st,write=((t,0),),moves=((t,2),))
    # Complete original raw grammar; reject incomplete and malformed.
    if tag=='read':
        mode,prev,best,args,k,z=v
        if a==3:
            if k or mode!='outside':return r(NO)
            if not best:return r(YES)
            # T1 old previous selection no longer needed, use as rank tally.
            return r(clear(1,rew((2,3),emit(tok(0),('out_neg',)))))
        if a not in (1,2):return r(NO)
        z=2*z+(a-1);k+=1
        if k<3:return r(('read',mode,prev,best,args,k,z),2)
        if mode=='outside':
            if z!=0:return r(NO)
            return r(clear(0,R('inside',prev,best)),2)
        if mode=='inside':
            if z==1:return r(rew((0,),pair_scan(prev,best)),2)
            if z in (2,3):
                # name strokes begin at pair index0; first stroke no advance.
                return r(rew((0,),R('name',prev,best,(int(z==2),False))),2)
            return r(NO)
        if mode=='name':
            b,seen=args
            if z==4:
                if not seen:return r(R('name',prev,best,(b,True)),2)
                if w[0]==2:return r(NO)
                return r(('name_advance2',prev,best,b),2,moves=((0,2),))
            if z==5 and seen:
                if w[0]==2:return r(NO)
                return r(('setlit',prev,best),2,moves=((0,2),)) if b else r(('setlit',prev,best),2)
            return r(NO)
    if tag=='name_advance2':
        prev,best,b=v
        if w[0]==2:return r(NO)
        return r(R('name',prev,best,(b,True)),moves=((0,2),))
    if tag=='setlit':
        prev,best=v
        return r(NO) if w[0]==2 else r(R('inside',prev,best),write=((0,1),))
    # Tautology test by physical opposite signed literal pair.
    if tag=='class_neg':
        prev,best,taut=v
        if w[0]==2:
            if taut:return r(R('outside',prev,best))
            return r(rew((0,3),('union',prev,best)))
        return r(('class_pos',prev,best,taut,w[0]),moves=((0,2),))
    if tag=='class_pos':
        prev,best,taut,neg=v
        if w[0]==2:return r(NO)
        return r(('class_neg',prev,best,taut or (neg==1 and w[0]==1)),moves=((0,2),))
    # Global surviving names are union of ALL non-taut clauses. Complete
    # first pass before any output, so mapping stays stable.
    if tag=='union':
        prev,best=v
        if w[0]==2:
            if w[3]!=2:return r(NO)
            return r(rew((0,1),('cmp',prev,best,1,0))) if prev else r(rew((0,2),('cmp',prev,best,2,0))) if best else r(rew((0,2),('copybest',prev)))
        if w[3]==2:return r(NO)
        return r(st,write=((3,int(w[0]==1 or w[3]==1)),),moves=((0,2),(3,2)))
    # Exact lexicographic order of ascending literal lists.
    # mode=0 equal so far; 1 first differing bit is A1; 2 is B1;
    # 3 proven A<B; 4 proven A>B. For pending 1/2, if opposite
    # side has no later literal the shorter list wins.
    if tag=='cmp':
        prev,best,t,mode=v
        A,B=w[0],w[t]
        if A==2 or B==2:
            if A!=B:return r(NO)
            order=(0,1,-1,-1,1)[mode]
            if t==1:
                if order<=0:return r(R('outside',prev,best))
                return r(rew((0,2),('cmp',prev,best,2,0))) if best else r(rew((0,2),('copybest',prev)))
            if order<0:return r(rew((0,2),('copybest',prev)))
            return r(R('outside',prev,best))
        if mode==0 and A!=B:mode=1 if A==1 else 2
        elif mode==1 and B==1:mode=3
        elif mode==2 and A==1:mode=4
        return r(('cmp',prev,best,t,mode),moves=((0,2),(t,2)))
    if tag=='copybest':
        prev=v[0]
        if w[0]==2:
            return r(R('outside',prev,True)) if w[2]==2 else r(NO)
        if w[2]==2:return r(NO)
        return r(st,write=((2,w[0]),),moves=((0,2),(2,2)))
    # Emit best clause in increasing old literal order, densely renamed
    # by unary rank on tape1 over global surviving variable pair mask.
    if tag=='out_neg':
        if w[2]==2:
            if w[3]!=2:return r(NO)
            return r(emit(tok(1),rew((1,2),('copy_prev',))))
        if w[3]==2:return r(NO)
        return r(('out_pos',w[2],w[3]),moves=((2,2),(3,2)))
    if tag=='out_pos':
        neg,used0=v
        if w[2]==2 or w[3]==2:return r(NO)
        pos=w[2];used=used0 or w[3]
        if neg and pos:return r(NO)
        nxt=('out_next',neg,pos)
        # Increment rank tally for every globally used name (whether
        # this selected clause uses it or not). Rank stroke count = index+1.
        if used:return r(rew((1,),('rank_inc',nxt)))
        if neg or pos:return r(NO)
        return r(('out_neg',),moves=((2,2),(3,2)))
    if tag=='rank_inc':
        nxt=v[0]
        if w[1]==1:return r(st,moves=((1,2),))
        if w[1]==0:return r(rew((1,),nxt),write=((1,1),))
        return r(NO)
    if tag=='out_next':
        neg,pos=v
        if neg or pos:return r(emit(tok(3 if neg else 2),('rank_emit',)))
        return r(('out_neg',),moves=((2,2),(3,2)))
    if tag=='rank_emit':
        if w[1]==1:return r(emit(tok(4),('rank_emit_advance',)))
        if w[1]==0:return r(emit(tok(5),('out_advance',)))
        return r(NO)
    if tag=='rank_emit_advance':return r(('rank_emit',),moves=((1,2),))
    if tag=='out_advance':return r(('out_neg',),moves=((2,2),(3,2)))
    if tag=='copy_prev':
        if w[2]==2:
            return r(start_pass(True)) if w[1]==2 else r(NO)
        if w[1]==2:return r(NO)
        return r(st,write=((1,w[2]),),moves=((1,2),(2,2)))
    raise AssertionError(st)

def compile_actual():
    states=[('start',)];ix={states[0]:0}
    # All 972 scans for every state: exact complete literal table.
    for st in states:
        for a,w in SCANS:
            d,_=canonical_step(st,a,w)
            if d not in (YES,NO) and d not in ix:ix[d]=len(states);states.append(d)
    q=len(states);W=N.width(q);out=bytearray(b'\1')*q+bytearray(b'\0')
    print('canonical native states',q,'serialized bits',q+2+q*972*(W+22),flush=True)
    for st in states:
        for a,w in SCANS:
            d,x=canonical_step(st,a,w)
            assert (x[10]==1 and x[4]==w[4]) or (x[10]==2 and x[4] in (1,2))
            out.extend(N.bits(q if d==YES else q+1 if d==NO else ix[d],W))
            for v in x:out.extend(N.bits(v,2))
    out.append(1)
    assert len(out)==q+2+q*972*(W+22)
    print('static output contract rows',q*972,flush=True)
    return out,q
def decode_native(E,q):
    W=N.width(q);R=W+22;start=q+1
    assert E[:q]==bytearray(b'\1')*q and E[q]==0 and E[-1]==1 and len(E)==q+2+q*972*R
    @functools.lru_cache(None)
    def read(i):
        row=E[start+i*R:start+(i+1)*R]
        d=0
        for v in row[:W]:d=2*d+v
        a=tuple(2*row[j]+row[j+1] for j in range(W,R,2))
        assert d<=q+1 and all(x<3 for x in a)
        return N.Row(d,a)
    return lambda s,a,w:read(N.scan_index(s,a,w))
def run(E,q,F):
    M=N.Machine(tuple(F),5,q,decode_native(E,q))
    # generous cubic polynomial independent of data, time actual transitions
    M.run(500*(len(F)+2)**3)
    assert M.s>=q,(M.s,M.t,len(F))
    if M.s!=q:return None,M.t
    right=2*len(F)+3
    assert all(1<=M.head[j]<=right and M.tapes[j].get(0)==2 and M.tapes[j].get(right)==2 and all(M.tapes[j].get(k,0) in (0,1) for k in range(1,right)) for j in ALL)
    T=M.tapes[4];h=M.head[4]
    assert all(T.get(i) in (1,2) for i in range(h))
    assert not any(v for i,v in T.items() if i>=h)
    return tuple(T[i]-1 for i in range(h)),M.t

def spec(C):
    ss=set()
    for c in C:
        a=frozenset(c)
        if any((j,1-b) in a for j,b in a):continue
        ss.add(tuple(sorted(a)))
    names=sorted({j for c in ss for j,b in c});ix={j:k for k,j in enumerate(names)}
    D=tuple(sorted(tuple((ix[j],b) for j,b in c) for c in ss))
    return N.encode_formula(D),names
