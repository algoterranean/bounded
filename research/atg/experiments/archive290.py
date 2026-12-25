"""Actual one-bit native rows for D290, restricted positive inputs only."""
from itertools import product
from collections import defaultdict
from functools import lru_cache

B = '_'
OPEN, CLOSE, POS, NEG, STROKE, END = '000','001','010','011','100','101'

@lru_cache(None)
def row(s, a, u, v):
    def r(ns, w1=u, w2=v, di=0, d1=0, d2=0, out=''):
        return ns,w1,w2,di,d1,d2,out
    if s == ('I',) and a == '<':
        return r(('P',0,'O',0,0,0,''),di=1,d1=1,d2=1)
    if s == ('W',):
        return r(('R',),d1=-1,d2=-1)
    if s == ('R',):
        if u == v == B: return r(('E',0),d1=1,d2=1)
        return r(s,d1=-(u != B),d2=-(v != B))
    if s[0] == 'E':
        k = s[1]; h=(u,v)[k]
        if h == B: return r(('A',) if u==v==B else ('X',))
        return r(('E',1-k),d1=1-k,d2=k,out=h)
    if s[0] != 'P': return r(('X',))
    _, phase, stage, sign, parity, nz, pref = s
    if a == '>' and stage == 'O' and pref == '':
        return r(('W',))
    if a not in '01': return r(('X',))
    t=pref+a
    def p(newstage=stage, newphase=phase, newsign=sign, newpar=parity,
          newnz=nz, newpref='', **kwargs):
        return r(('P',newphase,newstage,newsign,newpar,newnz,newpref),di=1,**kwargs)
    if len(t)<3: return p(newpref=t)
    if stage=='O' and t==OPEN: return p('S')
    if stage=='S' and t in (POS,NEG): return p('U',newsign=int(t==POS))
    if stage=='U':
        if t==STROKE: return p(newpar=1-parity,newnz=1)
        if t==END and nz:
            if phase and parity: return r(('W',))
            return p('C',newphase=int(not parity))
    if stage=='C' and t==CLOSE:
        z = str(sign)
        kwargs = {'w2':z,'d2':1} if phase else {'w1':z,'d1':1}
        return p('O',newsign=0,newpar=0,newnz=0,**kwargs)
    return r(('X',))

def lit(i,b):return (POS if b else NEG)+STROKE*i+END
def taut(i):return OPEN+lit(i,1)+lit(i,0)+CLOSE
def word(x,j,K,extra=0):
    m=len(x); odds=list(range(1,m+1,2)); evens=list(range(2,m+1,2))
    left=''.join(OPEN+lit(i,x[i-1])+CLOSE for i in odds)
    right=''.join(OPEN+lit(i,x[i-1])+CLOSE for i in evens)
    if K:
        d=(K-1).bit_length()
        D=48+extra
        i=next(i for i in range(3) if D>=24*i and (D-24*i)%9==0)
        z=(D-24*i)//9
        bits=format(j,f'0{d}b') if d else ''
        tag=OPEN+lit(1,1)+lit(1,0)+''.join(lit(1,int(a)) for a in bits)+lit(1,1)*z+CLOSE+taut(1)*i
        assert len(tag)==72+9*d+extra
    else: tag=''
    return left+right+tag,len(left)

def verify(raw,out):
    tokens=[raw[i:i+3] for i in range(0,len(raw),3)]
    k=0; M=0
    while k<len(tokens):
        assert tokens[k]==OPEN; k+=1
        sat=False
        while tokens[k]!=CLOSE:
            assert tokens[k] in (POS,NEG)
            sign=int(tokens[k]==POS); k+=1; j=0
            while tokens[k]==STROKE: j+=1; k+=1
            assert j and tokens[k]==END; k+=1; M=max(M,j)
            sat |= j <= len(out) and int(out[j-1])==sign
        assert sat
        k+=1
    assert len(out)==M

def native(raw,cut):
    s=('I',); q=0; p1=p2=0; t1={}; t2={}; out=''; crossed=[]; n=len(raw)
    a='<'+raw+'>'
    for step in range(1,(n+2)**2+1):
        ns,w1,w2,di,d1,d2,bit=row(s,a[q],t1.get(p1,B),t2.get(p2,B))
        for t,p,w in ((t1,p1,w1),(t2,p2,w2)):
            if w==B: t.pop(p,None)
            else:t[p]=w
        p1=max(0,p1+d1);p2=max(0,p2+d2);nq=max(0,min(q+di,n+1));out+=bit
        if q==cut and nq==cut+1 and ns not in (('A',),('X',)):
            crossed.append((ns,p1,p2,tuple(sorted(t1.items())),tuple(sorted(t2.items())),len(out)))
        q=nq;s=ns
        if s==('A',):return out,step,crossed
        assert s!=('X',)
    raise AssertionError('timeout')

checks=0
for m in range(2,9):
    records=set()
    for x in product((0,1),repeat=m):
        for j,K,extra in ((0,0,0),(0,1,0),(1,3,3),(4,5,6)):
            raw,cut=word(x,j,K,extra)
            out,step,crossed=native(raw,cut)
            assert out==''.join(map(str,x)) and len(crossed)==1
            assert step<=len(raw)+(m+1)//2+m+5 < (len(raw)+2)**2
            assert crossed[0][-1]==0
            verify(raw,out);records.add(crossed[0]);checks+=1
    assert len(records)==2**((m+1)//2)
print('D290 native accepting runs, assignment verification, exact crossing record counts:', checks)
