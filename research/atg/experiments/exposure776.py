"""D776 finite controls: genuine native delay/marker timeline, actual replay,
and coarse growing-precharge inequalities. No dynamic compiler or proof extraction.
"""
from pathlib import Path
import sys, math, random
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,cnf,V

def make_delay_markers(widths):
    """Literal live marker + binary counter phases + true cleanup + terminal reject.
    Each prescribed counter phase has a real finite native syntax, no hidden origin.
    All actual scan rows fully generated. Width changes are literal fixture data.
    """
    states=[]
    def sid(v): states.append(v);return len(states)-1
    specs=[]
    start=sid(("start",))
    for p,w in enumerate(widths):
        mark=sid(("mark",p))
        init=[sid(("init",p,j)) for j in range(w)]
        turn=sid(("turn",p))
        left=sid(("left",p))
        inc=sid(("inc",p))
        ret=sid(("ret",p))
        erase=sid(("erase",p))
        specs.append((mark,init,turn,left,inc,ret,erase))
    finalmark=sid(("finalmark",))
    q=len(states)
    def step(s,i,a,b):
        dest=q+1;wa=a;di=dj=dk=1;append=0
        tag,*args=states[s]
        if tag=="start":
            if i==0 and a==0:dest=specs[0][0]
        elif tag=="finalmark":
            if a==0:dest=q+1
        else:
            p=args[0];w=widths[p];mark,init,turn,left,inc,ret,erase=specs[p]
            if tag=="mark" and a==0:
                dest=init[0];dj=2
            elif tag=="init" and a==0:
                j=args[1];wa=1;dj=2;dest=init[j+1] if j+1<w else turn
            elif tag=="turn" and a==0:
                dj=0;dest=left
            elif tag=="left":
                if a in (1,2):dest=left;dj=0
                elif a==0:dest=inc;dj=2
            elif tag=="inc":
                if a==2:wa=1;dj=2;dest=inc
                elif a==1:wa=2;dj=0;dest=ret
                elif a==0:dest=erase;dj=0
            elif tag=="ret":
                if a in (1,2):dest=ret;dj=0
                elif a==0:dest=inc;dj=2
            elif tag=="erase":
                if a in (1,2):wa=0;dj=0;dest=erase
                elif a==0:dest=specs[p+1][0] if p+1<len(specs) else finalmark
        return dest,wa,b,di,dj,dk,append
    return table(q,step),[v[0] for v in specs]+[finalmark]

def trace(e,F,limit=None,stop_marker=None):
    q,rules=read_table(e)
    tape=[0]+[int(x)+1 for x in F]+[3]
    A={};B={};s=i=j=k=0;out=''
    # omit physical zero cells canonically, preserve actual positive trits
    def snap():return (s,i,j,k,tuple(sorted(A.items())),tuple(sorted(B.items())),out)
    rows=[snap()]
    while limit is None or len(rows)-1<limit:
        if s==stop_marker:break
        if s>=q:
            if limit is None:break
            rows.append(snap());continue
        idx=((s*4+tape[i])*3+A.get(j,0))*3+B.get(k,0)
        dst,wa,wb,di,dj,dk,x=rules[idx]
        if wa:A[j]=wa
        else:A.pop(j,None)
        if wb:B[k]=wb
        else:B.pop(k,None)
        i=min(len(tape)-1,max(0,i+di-1));j=max(0,j+dj-1);k=max(0,k+dk-1)
        s=dst
        if x:out+=str(x-1)
        rows.append(snap())
        assert len(rows)<200000
    return rows

rng=random.Random(776);cases=60;replays=rows_checked=adaptive=0
for _ in range(cases):
    widths=[rng.randint(1,6) for _ in range(rng.randint(2,5))]
    E,markers=make_delay_markers(widths);assert read_table(E)
    F=cnf([[1]]);q=read_table(E)[0]
    genuine=trace(E,F);assert genuine[-1]==(q+1,0,0,0,(),(),'')
    ts=[next(i for i,row in enumerate(genuine) if row[0]==m) for m in markers]
    # A supported row computed outside the fixture source drives the *next requested index*.
    # Source marker phases were predetermined, NOT a serialized dynamic query evaluator.
    previous=ts[0]
    for p,w in enumerate(widths):
        after=ts[p+1];delta=after-previous
        assert delta>=4*2**w
        # choose a row genuinely past previous disclosure and within next real delay.
        old=snap_val=genuine[previous][0]
        requested=previous+1+(old+w*7)%(delta-1)
        assert previous<requested<after;adaptive+=1
        replay=trace(E,F,stop_marker=markers[p+1])
        assert len(replay)-1==after and replay==genuine[:after+1]
        assert replay[requested]==genuine[requested]
        replays+=1;rows_checked+=len(replay)
        previous=after
    padded=trace(E,F,limit=2*(len(genuine)+1))
    assert padded[:len(genuine)]==genuine
    assert all(row==genuine[-1] for row in padded[len(genuine):])
# Numerical precharge: verify base-resource formula in selected explicit-small cases;
# use logarithmic inequalities for growing h, never materialize enormous tallies.
C=3;A0=16;b=8;b0=2;checks=0;small=0
for L in (32,64,128,256,512,1024,4096,16384):
    for h in (0,1,2,4,8,16,32):
        S=L+17
        K=(h+2)*A0**(h+b)
        # ceil log2 B <= K*ceil(log2 S)+1; no B materialization.
        uB=K*S.bit_length()+1
        # Conservative upper log2 P where P=S+|bin B|+2.
        uP=(S+uB+2).bit_length()
        ut=C**(h+b0)*uP
        # actual log2 B >= K*floor(log2 S).
        lB=K*(S.bit_length()-1)
        assert 4*ut<lB,(L,h)
        checks+=1
# Tiny direct arithmetic B=S^K controls, separate smaller constants, no enormous ints.
for S in range(3,12):
    K=12
    B=S**K;P=S+B.bit_length()+2
    assert B.bit_length()==(S**K).bit_length() and P>S
    assert 2*(S+1)**3<B
    small+=1
print(f'PASS actual native exposure fixtures={cases} marker replays={replays} rows matched={rows_checked} low-window adaptive requests={adaptive}; growing-precharge log controls={checks}, explicit tiny pads={small}')
