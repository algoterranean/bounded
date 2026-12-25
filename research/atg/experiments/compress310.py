"""Finite control for D310 dispatch and silent segment collapse.

The sample transducer stores its complete small word, so it intentionally does
NOT satisfy the asymptotically compressed memory condition. Check actual
physical input movement, exact event count and canonical witness extraction.
"""
from itertools import product
OPEN,CLOSE,POS,NEG,STROKE,END='000','001','010','011','100','101'
def lit(j,b):return (POS if b else NEG)+STROKE*j+END
def clause(xs):return OPEN+''.join(lit(*x) for x in xs)+CLOSE
def parse(raw):
    ts=[raw[i:i+3] for i in range(0,len(raw),3)]; out=[];i=0
    while i<len(ts):
        assert ts[i]==OPEN;i+=1;c=[]
        while ts[i]!=CLOSE:
            b=ts[i]==POS;assert ts[i] in (POS,NEG);i+=1;j=0
            while ts[i]==STROKE:j+=1;i+=1
            assert ts[i]==END and j>0;i+=1;c.append((j,b))
        i+=1;out.append(c)
    return out
def verify(raw,w):
    cs=parse(raw);m=max((j for c in cs for j,b in c),default=0)
    return len(w)==m and all(any(int(w[j-1])==b for j,b in c) for c in cs)
def slow_search(raw):
    m=max((j for c in parse(raw) for j,b in c),default=0)
    for bits in product('01',repeat=m):
        w=''.join(bits)
        # This whole bounded search is silent after the actual right wall has
        # been scanned; its cost is NOT part of the native visible phase.
        if verify(raw,w):return w
    return None
def macro(state,scan):
    # Physical local action: (next state, one-cell move, emitted bit, halt)
    typ,a=state
    if typ=='L':
        assert scan=='<';return ('R',''),1,'',False
    if typ=='R':
        if scan in '01':return ('R',a+scan),1,'',False
        assert scan=='>'
        w=slow_search(a)
        assert w is not None
        if not w:return ('done',''),0,'',True
        return ('O',w[1:]),0,w[0],not w[1:]
    assert typ=='O' and scan=='>' and a
    return ('O',a[1:]),0,a[0],not a[1:]
def run(raw,cut=20):
    tape='<'+raw+'>';h=0;steps=0;n=len(raw);state=('count',(0,''));out=''
    while True:
        steps+=1;scan=tape[h];typ,c=state
        if typ=='count':
            c,prefix=c
            if scan=='<':
                h+=1;continue
            if scan in '01':
                h+=1;state=('count',(c+1,prefix+scan if c<cut else ''));continue
            assert scan=='>' and c==n
            if n<=cut:
                assert len(prefix)==n
                w=slow_search(prefix);assert w is not None
                if not w:break
                out+=w[0];state=('O',w[1:])
                if len(w)==1:break
                continue
            h-=1;state=('rewind',n)
        elif typ=='rewind':
            h-=1
            if c==1:
                assert h==0 and steps==2*n+2
                state=('L','')
            else:state=('rewind',c-1)
        else:
            state,d,em,halt=macro(state,scan);h=max(0,min(n+1,h+d));out+=em
            if halt:break
    assert verify(raw,out)
    assert steps<=(n+2)**2-(2*n+2)
    assert steps+(2*n+2)<=(n+2)**2
    return steps
words=['',clause([(1,0)]),clause([(1,1)])]
for m in range(1,8):
    for bits in product((0,1),repeat=m):
        w=''.join(clause([(j,b)]) for j,b in enumerate(bits,1))
        words.append(w)
        words.append(w+clause([(1,1),(1,0)]))
for raw in words:run(raw)
print('D310 dispatch/silent-event controls:',len(words))
