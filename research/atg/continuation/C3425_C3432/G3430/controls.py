"""Actual finite nested cap catalogues; each stage one literal native code.
Neither catalogue is a general SAT algorithm. No proof of collection here.
"""
from pathlib import Path
import sys,itertools
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
def raw(C):return tuple(N.encode_formula(C))
def truth(f):
    return next((w for w in itertools.product((0,1),repeat=1) if Q.val(Q.mark(f),Q.mark(w))),None)
def code(forms):
    names=[('begin',),()];ids={x:i for i,x in enumerate(names)}
    for f in forms:
        for j in range(1,len(f)+1):
            if f[:j] not in ids:ids[f[:j]]=len(names);names.append(f[:j])
    q=len(names);rows=[]
    for idx in range(q):
        for a in range(4):
            if idx==0:dest,move=1,2
            elif a in (1,2) and names[idx]+(a-1,) in ids:dest,move=ids[names[idx]+(a-1,)],2
            elif a==3 and names[idx] in forms and forms[names[idx]] is not None:dest,move=q,1
            else:dest,move=q+1,1
            rows.extend([N.Row(dest,(0,)*5+(move,)+(1,)*5)]*243)
    E=N.serialize(tuple(rows),q,5)
    assert N.parse(E,5)==(q,tuple(rows));return E,q,tuple(rows)
def evaluate(forms):
    E,q,rs=code(forms);cap=max(map(len,forms))+2;signs={};sz=steps=checks=0
    for f,w in forms.items():
        M=N.Machine(f,5,q,lambda s,a,b:rs[N.scan_index(s,a,b)])
        rows=[P.snap(M)]
        while M.s<q and M.t<cap:M.step();rows.append(P.snap(M))
        assert M.s>=q
        yes=M.s==q;assert yes==(w is not None)
        z=Q.packet(P.build(E,f,rows,2,w if yes else None))
        for x in itertools.product((0,1),repeat=1):
            assert Q.qcheck(E,Q.mark((1,1)),Q.mark(f),Q.mark(x),z,(q,rs));checks+=1
        sz+=len(z);steps+=len(rows)-1;signs[f]=yes
    return signs,(len(E),cap,len(forms),sz,steps,checks)
# Arbitrary nonmonotone inner truth relation on bounded parameter box.
Y=(0,1);X=range(4)
pos=raw((((0,1),),));neg=raw((((0,1),),((0,0),)))
table={(x,y):(pos if (x==1 or (x==2 and y==1)) else neg) for x in X for y in Y}
F1={f:truth(f) for f in table.values()};S1,st1=evaluate(F1)
# Use all inner signs as parameters to compile outer existential over y.
outer={}
for x in X:
    C=[((0,not bool(y)),) for y in Y if not S1[table[x,y]]]
    C += [((0,True),(0,False))]*3 # explicit larger new box
    outer[x]=raw(C)
F2={f:truth(f) for f in outer.values()};S2,st2=evaluate(F2)
assert st2[1]>st1[1]
chart=[S2[outer[x]] for x in X]
assert chart==[False,True,True,False]
assert chart==[any(S1[table[x,y]] for y in Y) for x in X]
print('inner same-code codebits cap packets Qbits steps challengechecks',st1)
print('outer NEW same-code codebits cap packets Qbits steps challengechecks',st2)
print('nested local formula charts',len(chart),'truth',chart,'new cap greater than old')
