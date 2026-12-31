"""Expanded syntax mirror of actual normalized checkLinePlus (tags 0..18).
Explicit paid forms; no proof-soundness reflection. Numeric conversion uses
historical gnumTerm/gnumDF and Lean's List Line encoder via Lean endpoints.
"""
Z=('z',);V=lambda i:('v',i);S=lambda t:('s',t);ADD=lambda x,y:('a',x,y);MUL=lambda x,y:('m',x,y)
EQ=lambda x,y:('eq',x,y);IMP=lambda f,g:('imp',f,g);NEG=lambda f:('neg',f);ALL=lambda f:('all',f);EX=lambda f:('ex',f)
def AND(f,g):return NEG(IMP(f,NEG(g)))
# exact De Bruijn under-map; lift inserted term by binder depth
def tree_map(x,mode,d=0,t=None):
    tag=x[0]
    if tag=='v':
        i=x[1]
        if mode=='shift':return V(i+d)
        if i<d:return x
        if mode=='inst':return tree_map(t,'shift',d) if i==d else V(i-1)
        if mode=='lift':return V(i+1)
        if mode=='next':return S(x) if i==d else x
        raise ValueError('mode')
    if tag=='z':return x
    return (tag,)+tuple(tree_map(y,mode,d+int(tag in ('all','ex')),t)for y in x[1:])
def inst(f,t):return tree_map(f,'inst',0,t)
def lift(f):return tree_map(f,'lift')
def induction(f):return IMP(AND(inst(f,Z),ALL(IMP(f,tree_map(f,'next')))),ALL(f))
PA=[ALL(NEG(EQ(S(V(0)),Z))),
    ALL(ALL(IMP(EQ(S(V(1)),S(V(0))),EQ(V(1),V(0))))),
    ALL(EQ(ADD(V(0),Z),V(0))),
    ALL(ALL(EQ(ADD(V(1),S(V(0))),S(ADD(V(1),V(0)))))),
    ALL(EQ(MUL(V(0),Z),Z)),
    ALL(ALL(EQ(MUL(V(1),S(V(0))),ADD(MUL(V(1),V(0)),V(1)))))]
TERM={'z':0,'v':1,'s':1,'a':2,'m':2}
FORM={'eq':2,'imp':2,'neg':1,'all':1,'ex':1}
def term(x):
    if not isinstance(x,tuple) or not x or x[0] not in TERM or len(x)!=TERM[x[0]]+1:return False
    if x[0]=='v':return type(x[1]) is int and x[1]>=0
    return all(term(v)for v in x[1:])
def form(x):
    if not isinstance(x,tuple)or not x or x[0]not in FORM or len(x)!=FORM[x[0]]+1:return False
    return all((term if x[0]=='eq'else form)(v)for v in x[1:])
# Operand schema F=formula AST/T=term AST/I=reverse prior line index/N=axiom index
SPEC=['F','FF','FFF','F','F','I','II','T','FTT','N','F','I','FT','FF','FF','FT','F','F','FF']
def check(prev,tag,args):
    if type(tag)is not int or not 0<=tag<19 or len(args)!=len(SPEC[tag]):return None
    for a,t in zip(args,SPEC[tag]):
        if not({'F':form,'T':term,'I':lambda v:type(v)is int and 0<=v<len(prev),'N':lambda v:type(v)is int and 0<=v<len(PA)}[t])(a):return None
    f=args[0]
    if tag==0:return IMP(f,f)
    if tag==1:return IMP(f,IMP(args[1],f))
    if tag==2:
        g,h=args[1:];return IMP(IMP(f,IMP(g,h)),IMP(IMP(f,g),IMP(f,h)))
    if tag==3:return IMP(NEG(NEG(f)),f)
    if tag==4:return IMP(f,NEG(NEG(f)))
    if tag==5:
        q=prev[f];return IMP(NEG(q[2]),NEG(q[1])) if q[0]=='imp' else None
    if tag==6:
        q=prev[f];return q[2] if q[0]=='imp' and q[1]==prev[args[1]] else None
    if tag==7:return EQ(f,f)
    if tag==8:
        s,t=args[1:];return IMP(EQ(s,t),IMP(inst(f,s),inst(f,t)))
    if tag==9:return PA[f]
    if tag==10:return induction(f)
    if tag==11:return ALL(prev[f])
    if tag==12:return IMP(ALL(f),inst(f,args[1]))
    if tag==13:
        g=args[1];return IMP(ALL(IMP(f,g)),IMP(ALL(f),ALL(g)))
    if tag==14:
        g=args[1];return IMP(ALL(IMP(lift(f),g)),IMP(f,ALL(g)))
    if tag==15:return IMP(inst(f,args[1]),EX(f))
    if tag==16:return IMP(NEG(ALL(NEG(f))),EX(f))
    if tag==17:return IMP(EX(f),NEG(ALL(NEG(f))))
    if tag==18:
        g=args[1];return IMP(IMP(NEG(g),NEG(f)),IMP(f,g))
def verify(lines,target):
    prev=[]
    for tag,args,out in lines:
        if not form(out):return False
        got=check(prev,tag,args)
        if got!=out:return False
        prev.insert(0,out)
    return bool(prev) and prev[0]==target
def finish(seq):
    prev=[];ls=[]
    for tag,args in seq:
        out=check(prev,tag,args);assert out is not None
        ls.append((tag,args,out));prev.insert(0,out)
    return tuple(ls)
