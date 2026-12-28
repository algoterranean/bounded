from itertools import product
import json, random, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1497_C1504'/'E1502'))
from affine_bank import encode,parse,width,verify,mark,unmark,TAG0,TAG1,DELIM,tag
R=random.Random(1575)
MAGIC=(1,1,0,1,0,0)

def ct(clauses,x):return tuple(int(any(x[j]==s for j,s in c)) for c in clauses)
def bank(clauses):
    n=width(clauses); out=[]
    for j in range(len(clauses)):
        want=tuple(int(i!=j) for i in range(len(clauses)))
        out.append(next(x for x in product((0,1),repeat=n) if ct(clauses,x)==want))
    assert all(all(ct(clauses,x))==False for x in product((0,1),repeat=n))
    return out
def ev(g,c,y):
    vals=[]
    for t,a,b in g:
        if t=='c': vals.append(int(c[a]==b))
        elif t=='y':vals.append(int(y[a]==b))
        elif t=='k':vals.append(a)
        elif t=='a':vals.append(vals[a]&vals[b])
        elif t=='o':vals.append(vals[a]|vals[b])
        else:raise ValueError(t)
    return vals
def support(g,small=True):
    states=[]
    for op,a,b in g:
        if op=='c' and b==0: s={frozenset([a])}
        elif op=='k' and a==0:s=set()
        elif op in ('c','y','k'):s={frozenset()}
        elif op=='o':s=states[a]|states[b]
        elif op=='a':
            s=set()
            for u in states[a]:
                for v in states[b]:
                    w=None if u is None or v is None else u|v
                    s.add(None if small and (w is None or len(w)>1) else w)
        else:raise ValueError(op)
        states.append(s)
    return states[-1]
def validate(clauses,r,g):
    m=len(clauses)
    if not isinstance(r,int) or r<0 or not g:return False
    for i,(op,a,b) in enumerate(g):
        if not isinstance(a,int) or not isinstance(b,int):return False
        if op=='c' and 0<=a<m and b in (0,1):continue
        if op=='y' and 0<=a<r and b in (0,1):continue
        if op=='k' and a in (0,1) and b==0:continue
        if op in ('a','o') and 0<=a<i and 0<=b<i:continue
        return False
    return True

def hdr(r,g):
    data=json.dumps([r,g],separators=(',',':')).encode()
    bits=tuple((a>>i)&1 for a in data for i in range(7,-1,-1))
    return tuple(tag(x) for x in (*MAGIC,*bits))+(DELIM,)
def truth_gate(ins,out,func):
    clauses=[]
    for vals in product((0,1),repeat=len(ins)):
        v=1-func(vals)
        # exclude input vals and wrong output v
        clauses.append(tuple((j,1-b) for j,b in zip((*ins,out),(*vals,v))))
    return clauses
def compile(clauses,r,g):
    assert validate(clauses,r,g)
    n=width(clauses); m=len(clauses)
    z0=1+n+r; h0=z0+m;body=list(hdr(r,g))
    for j,c in enumerate(clauses):
        z=z0+j
        body.append(((z,0),)+tuple((i+1,s) for i,s in c))
        body.extend(((z,1),(i+1,1-s)) for i,s in c)
    for k,(op,a,b) in enumerate(g):
        out=h0+k
        if op=='c':body+=truth_gate([z0+a],out,lambda vals:int(vals[0]==b))
        elif op=='y':body+=truth_gate([1+n+a],out,lambda vals:int(vals[0]==b))
        elif op=='k':body.append(((out,a),))
        elif op=='a':body+=truth_gate([h0+a,h0+b],out,lambda vals:vals[0]&vals[1])
        elif op=='o':body+=truth_gate([h0+a,h0+b],out,lambda vals:vals[0]|vals[1])
    body.append(((h0+len(g)-1,1),))
    return encode(tuple(body))
def decode(clauses,F):
    cs=parse(F)
    if cs is None:return None
    bits=[]
    for c in cs:
        if c==DELIM:break
        if c==TAG0:bits.append(0)
        elif c==TAG1:bits.append(1)
        else:return None
    else:return None
    if tuple(bits[:len(MAGIC)])!=MAGIC:return None
    bs=bits[len(MAGIC):]
    if len(bs)%8:return None
    try:
        r,g=json.loads(bytes(sum(bs[i+j]<<(7-j) for j in range(8)) for i in range(0,len(bs),8)))
        g=tuple(tuple(q) for q in g)
        if not validate(clauses,r,g) or compile(clauses,r,g)!=tuple(F):return None
    except (ValueError,TypeError,IndexError):return None
    return r,g
def lift(clauses,g,x,y):
    c=ct(clauses,x);v=ev(g,c,y)
    return mark((0,)+tuple(x)+tuple(y)+c+tuple(v))
cases=accepted=raw_checks=bank_lifts=escapes=independent=0
for n in range(2,6):
    clauses=(((0,1),),)+tuple(((i,0),(i+1,1)) for i in range(n-1))+(((n-1,0),),)
    B=bank(clauses); m=len(clauses); r=2
    for trial in range(45):
        # half tests limited negative branch by OR of simple positive+negative pairs
        if trial%2==0:
            j,k=R.sample(range(m),2)
            g=[('c',j,0),('c',k,1),('a',0,1),('c',k,0),('c',j,1),('a',3,4),('o',2,5),('y',R.randrange(r),R.randrange(2)),('a',6,7)]
        else:
            g=[]
            for i in range(11):
                if i<3 or R.randrange(2)==0:
                    g.append(('c',R.randrange(m),R.randrange(2)) if R.randrange(2) else ('y',R.randrange(r),R.randrange(2)))
                else:g.append((R.choice(('a','o')),R.randrange(i),R.randrange(i)))
        g=tuple(g);F=compile(clauses,r,g);assert decode(clauses,F)==(r,g)
        exact=support(g,False); small=support(g,True)
        assert small=={s if len(s)<=1 else None for s in exact}
        hit=False; full=False
        for x in B:
            for y in product((0,1),repeat=r):
                good=ev(g,ct(clauses,x),y)[-1]
                assert verify(F,lift(clauses,g,x,y))==bool(good);raw_checks+=1
                if good: bank_lifts+=1;hit=True
        for x in product((0,1),repeat=n):
            for y in product((0,1),repeat=r):
                if ev(g,ct(clauses,x),y)[-1]:
                    full=True
                    if None not in small:
                        assert any(ev(g,ct(clauses,w),y)[-1] for w in B)
        assert not hit or full
        if None not in small:assert full==hit;accepted+=1
        if full and not hit:assert None in small;escapes+=1
        cases+=1
# sharp MUS obstruction with two distinct negative clause indices
clauses=(((0,1),),((1,1),),((0,0),(1,0)))
B=bank(clauses);g=(('c',0,0),('c',1,0),('a',0,1))
F=compile(clauses,0,g);assert decode(clauses,F)==(0,g)
assert verify(F,lift(clauses,g,(0,0),()))
assert all(not verify(F,lift(clauses,g,x,())) for x in B)
assert None in support(g)
print('fresh exact raw circuit/decode+DP',cases,'accepted structural',accepted,'raw bank checks',raw_checks,'valid lifts',bank_lifts,
      'unsupported true escapes',escapes,'explicit two-negative barrier',1)
