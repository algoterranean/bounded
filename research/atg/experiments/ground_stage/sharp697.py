#!/usr/bin/env python3
"""Actual sample formation for sharply bounded IND universalization.
Formula A(x,p)=exists i<=|p| (msp(p,i)=x). Roots are mathematical proof
obligations; this script certifies formation only, no proof registry mutation."""
import json,copy
from pathlib import Path
from formation604 import formation,digest,fn,var,eq,neg,le,AND,imp,ZERO,ONE,TWO
P=Path(__file__).resolve().parent
lib=copy.deepcopy(json.loads((P/'stream606_library.json').read_text()))
def add(d):
    codes=formation(lib)['formation_codes']
    def form(t,ix):
        if 'var' in t:return ['arg',ix[t['var']]]
        if 'const' in t:return ['sym',codes[t['const']],[]]
        return ['sym',codes[t['fun']],[form(a,ix) for a in t['args']]]
    if d['kind']=='term':code=digest(['term',len(d['params']),form(d['body'],{p:i for i,p in enumerate(d['params'])})])
    else:code=digest(['rec',len(d['params'])]+[codes[d[k]] for k in ('g','h0','h1','bound')])
    alias=next((n for n,c in codes.items() if c==code),None)
    if alias:return alias
    lib['symbols'].append(d); formation(lib); return d['name']
def term(n,ps,t):return add(dict(name=n,kind='term',params=ps,body=t))
def rec(n,ps,g,h,b):return add(dict(name=n,kind='rec',params=ps,g=g,h0=h,h1=h,bound=b))
def IF(c,a,b):return fn('If606',c,a,b)
def LE(a,b):return fn('LE606',a,b)
def EQ(a,b):return fn('Eq606',a,b)
x,p,y,z,u=map(var,('x','p','y','z','u'))
ps=['x','p']; psy=ps+['y']; psz=psy+['z']; succ=lambda a:fn('S',a)
ln=lambda a:fn('len',a)
Beta=lambda i:EQ(fn('msp',p,i),x)
g=term('Sharp697WG',ps,IF(Beta(ZERO),ZERO,ONE)); b=term('Sharp697WB',psy,succ(ln(y)))
j=ln(y); h=term('Sharp697WH',psz,IF(LE(z,j),z,IF(Beta(succ(j)),succ(j),succ(succ(j)))))
w=rec('Sharp697W',ps,g,h,b)
W=lambda t:fn(w,x,p,t)
a=term('Sharp697A',ps,LE(W(p),ln(p)))
A=lambda t:fn(a,t,p)
# Interval search: pack lo + B*hi, B=x#1; actual bounded Slice helpers retain lo.
B=fn('smash',x,ONE)
lo=fn('Slice606',z,ZERO,ln(x),fn('Bound606',x,x),fn('WorkClock606',x,x))
hi=fn('msp',z,ln(x)); mid=fn('msp',fn('add',lo,hi),ONE)
pack=lambda l,r:fn('add',l,fn('mul',B,r))
g2=term('Sharp697IG',ps,pack(ZERO,x));b2=term('Sharp697IB',psy,fn('mul',B,B))
h2=term('Sharp697IH',psz,IF(LE(hi,succ(lo)),z,IF(A(mid),pack(mid,hi),pack(lo,mid))))
f=rec('Sharp697I',ps,g2,h2,b2)
r=term('Sharp697R',ps,fn('msp',fn(f,x,p,x),ln(x))); R=fn(r,x,p)
roots={
 'witness':imp(le(W(y),ln(y)),eq(Beta(W(y)),ONE)),
 'membership':imp(AND(le(u,ln(y)),eq(Beta(u),ONE)),le(W(y),ln(y))),
 'char':{'iff':[eq(A(x),ONE),le(W(p),ln(p))]},
 'IND':imp(AND(eq(A(ZERO),ONE),eq(A(x),ZERO)),AND(neg(eq(R,ZERO)),le(R,x),eq(A(fn('Pred606',R)),ONE),eq(A(R),ZERO)))}
for name in [w,a,f,r]:print(name,formation(lib)['formation_codes'][name])
for key,root in roots.items():print(json.dumps({'name':key,'paper_root':root,'status':'paper theorem; not machine proof authenticated'},sort_keys=True,separators=(',',':')))
print('formed symbols:',len(lib['symbols']),'schemas:',len(formation(lib)['schemas']))
