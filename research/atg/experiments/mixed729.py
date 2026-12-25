#!/usr/bin/env python3
"""Constant-control v1 solver for ≤r mixed-polarity names anywhere.
Build actual reachable control-state rows; exact two-pass clock."""
import itertools,sys,random
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'baseline'/'Track_A'))
from checks import table,read_table,run,cnf,V
ORIG=(2,2); BLANK=(0,0); UNUSED=(0,1); NEG=(1,1); POS=(2,1); MIX=(1,2)
AC=('accept',); RJ=('reject',); BOOT=('boot',); BACK=('inputback',)
def build(r):
    full=(1<<(1<<r))-1
    def literal_mask(rank,sign):
        return sum(1<<a for a in range(1<<r) if ((a>>(rank-1))&1)==sign)
    # Parse tuples: pass,phase,sign,prefix,feasible mask,clause mask,mixed rank.
    def parse(ps,ph='start',sg=0,p='',G=0,C=0,j=0):return ('parse',ps,ph,sg,p,G,C,j)
    def tr(state,i,a,b):
        cell=(a,b)
        def go(d,wr=cell,im=1,wm=1,out=0):return (d,*wr,im,wm,wm,out)
        def rej():return go(RJ)
        if state==BOOT:
            return go(parse(1),ORIG,im=2) if i==0 and cell==BLANK else rej()
        if state==BACK:
            if cell!=ORIG:return rej()
            if i==0:return go(parse(2,G=full),im=2)
            if i in (1,2):return go(BACK,im=0)
            return rej()
        if state[0]=='rewind':
            _,ps,G,C=state
            if cell==ORIG:return go(parse(ps,'after',G=G,C=C))
            if cell in (UNUSED,NEG,POS,MIX):return go(state,wm=0)
            return rej()
        if state[0]=='out':
            _,assignment,j=state
            if cell==BLANK:return go(AC)
            if cell==MIX:
                j+=1
                if j>r:return rej()
                bit=assignment>>(j-1)&1
            elif cell in (UNUSED,NEG,POS):bit=int(cell==POS)
            else:return rej()
            return go(('out',assignment,j),wm=2,out=1+bit)
        _,ps,ph,sg,p,G,C,j=state
        if i==3:
            if cell!=ORIG or p!='' or ph not in ('start','open'):return rej()
            if ps==1:
                if ph=='start':return go(AC)
                return go(BACK,im=0)
            if not G:return rej()
            assignment=(G&-G).bit_length()-1
            return go(('out',assignment,0),wm=2)
        if i not in (1,2):return rej()
        if ps==1:
            if cell==BLANK:wr=UNUSED
            elif cell in (ORIG,UNUSED,NEG,POS,MIX):wr=cell
            else:return rej()
        else:
            if cell not in (ORIG,UNUSED,NEG,POS,MIX):return rej()
            wr=cell
            if ph=='more' and p=='' and cell==MIX:
                j+=1
                if j>r:return rej()
        p+=str(i-1)
        if len(p)<3:return go(parse(ps,ph,sg,p,G,C,j),wr,im=2)
        tok=int(p,2)
        if ph in ('start','open') and tok==0:return go(parse(ps,'sign',G=G),wr,im=2)
        if ph in ('sign','after') and tok in (2,3):return go(parse(ps,'first',int(tok==2),G=G,C=C),wr,im=2)
        if ph in ('first','more') and tok==4:return go(parse(ps,'more',sg,G=G,C=C,j=j),wr,im=2,wm=2)
        if ph=='more' and tok==5:
            want=POS if sg else NEG
            if cell not in (UNUSED,NEG,POS,MIX):return rej()
            if ps==1:wr=want if cell in (UNUSED,want) else MIX
            elif cell==MIX:
                if not 1<=j<=r:return rej()
                C |= literal_mask(j,sg)
            elif cell==want:C=full
            else:return rej()
            return go(('rewind',ps,G,C),wr,im=2,wm=0)
        if ph=='after' and tok==1:
            if ps==2:
                G &= C
                if not G:return rej()
            return go(parse(ps,'open',G=G),wr,im=2)
        return rej()
    # Finite reachability of control tuples (over arbitrary physical trit observations).
    states=[BOOT];ids={BOOT:0};rows=[]
    for state in states:
        rr=[]
        for i,a,b in itertools.product(range(4),range(3),range(3)):
            d,*act=tr(state,i,a,b)
            if d not in (AC,RJ) and d not in ids:ids[d]=len(states);states.append(d)
            rr.append((d,*act))
        rows.append(rr)
    q=len(states)
    def native(s,i,a,b):
        d,*act=rows[s][(i*3+a)*3+b]
        return (q if d==AC else q+1 if d==RJ else ids[d],*act)
    E=table(q,native)
    assert read_table(E) is not None
    return E,q
def padded(E,h=3,extra=7):
    old,rules=read_table(E);q=old+extra;assert h>=1 and q>=old+h
    def tr(s,i,a,b):
        if s==0 and i==0 and a==b==0:return (h,a,b,2,1,1,0)
        if h<=s<h+old:
            if s==h:
                # Reuse standalone boot destination and writes, but hold input after prefix dispatch.
                d,aw,bw,im,am,bm,out=rules[0]
                return (h+d,aw,bw,1,am,bm,out) if i in (1,2,3) and a==b==0 else (q+1,a,b,1,1,1,0)
            d,*act=rules[((s-h)*4+i)*9+a*3+b]
            return ((h+d if d<old else q+d-old),*act)
        return (q+1,a,b,1,1,1,0)
    return table(q,tr)
def mixed_count(C):
    signs={}
    for clause in C:
        for lit in clause:signs.setdefault(abs(lit),set()).add(lit>0)
    return sum(len(v)==2 for v in signs.values())
def sat(C):
    m=max((abs(lit) for cl in C for lit in cl),default=0)
    if m>12:return None
    F=cnf(C)
    return any(V(F,''.join(a)) for a in itertools.product('01',repeat=m))
if __name__=='__main__':
    for r in (0,1,2):
        E,q=build(r)
        tests=[[],[[1]],[[1,-1]],[[1],[-1]],[[3,9],[-3,5]],[[120,-4],[300,120]],[[120,-120],[-5],[300]],[[5,-13],[-5,13]]]
        rng=random.Random(729+r)
        for _ in range(20):
            C=[[rng.choice((-1,1))*rng.randrange(1,5) for _ in range(rng.randrange(1,4))] for _ in range(rng.randrange(1,4))]
            tests.append(C)
        checked=0
        for C in tests:
            if mixed_count(C)>r:continue
            F=cnf(C);ok,out,t=run(E,F);gt=sat(C)
            if gt is not None:assert ok==gt,(r,C,gt,ok)
            elif C:assert ok # explicitly supplied larger examples are satisfiable
            if ok:
                assert V(F,out)
                S=sum(abs(lit) for cl in C for lit in cl);m=len(out)
                assert t==(2 if not C else 3*len(F)+2*S+m+5),(r,C,t,len(F),S,m)
                assert t<=(len(F)+2)**2
            checked+=1
        if r==1:
            for bad in ('000','000001','000010101001','000010100101','111','0'):
                assert not run(E,bad)[0]
            assert not run(E,cnf([[1,-1,2,-2]]))[0]
            print('r=1 six malformed/empty-clause and one out-of-class rejection controls')
            EP=padded(E)
            for C in ([],[[120,-120],[-5],[300]]):
                F=cnf(C);ok,out,t=run(EP,F);assert ok and V(F,out)
                assert t==(3 if not C else 3*len(F)+2*sum(abs(lit) for cl in C for lit in cl)+len(out)+6) and t<=(len(F)+2)**2
            print('r=1 padded prefix exact controls 2; empty3')
        print(f'Z729 r={r}: {q} live states, {len(E)} bits; {checked} structural controls, exact native clock')
