#!/usr/bin/env python3
"""R598 literal candidate-term instances, pending authentic native PV compilation review.
Does not assert review or substitute standard evaluation for a ground interpretation.
"""
import json
from pathlib import Path
from provenance601 import canonical,digest,substitute,formula
HERE=Path(__file__).resolve().parent

def v(x):return {'var':x}
def c(x):return {'const':x}
def f(x,*a):return {'fun':x,'args':list(a)}
def r(x,*a):return {'rel':x,'args':list(a)}
def eq(a,b):return {'eq':[a,b]}
def neg(a):return {'not':a}
def AND(*a):return {'and':list(a)}
def OR(*a):return {'or':list(a)}
def imp(a,b):return {'implies':[a,b]}
def iff(a,b):return {'iff':[a,b]}
ZERO=c('0'); ONE=f('S',ZERO); TWO=f('S',ONE); C=c('c')
S=lambda a:f('S',a); add=lambda a,b:f('add',a,b); mul=lambda a,b:f('mul',a,b)
len_=lambda a:f('len',a); msp=lambda a,b:f('msp',a,b); le=lambda a,b:r('le',a,b)
def nat(n):
    assert n>=0
    if n==0:return ZERO
    if n==1:return ONE
    x=mul(TWO,nat(n//2)); return S(x) if n%2 else x
BIT=lambda c,i:f('Bit598',c,i)
P=lambda z,c:f('PrefixScan598',z,c)
Q=lambda c:f('Qprefix598',c)
HI=lambda c:f('FirstAppendHi598',c)
LO=lambda c:f('FirstAppendLo598',c)
T=lambda c:f('T598',c)
W=lambda c,y:r('Wrun',c,y)
GOOD=lambda y:r('Good',y)
RUN=lambda c,y:f('Run',c,y)
SUCC=lambda c,y,z:r('Succ',c,y,z)
TRACE=lambda c,y,z:r('Trace',c,y,z)
VALID=lambda c:r('Valid',c)
YPLUS=nat(7689240575); YMINUS=nat(5543854079)
X=v('x');Y=v('y');Z=v('z');I=v('i');U=v('u')
def offset(x):return add(add(add(Q(x),ONE),len_(add(Q(x),ONE))),nat(10))
def inc(z,x):
    j=len_(msp(z,ONE)); old=P(msp(z,ONE),x)
    return AND(eq(old,j),le(S(S(j)),len_(x)),eq(BIT(x,j),ONE))
CIT='results/R/cycle598.md; results/Z/cycle32.md §Z32a; results/L/cycle22.md encoding; baseline/Track_A/checks.py v1 raw controls'
SC=[]
def schema(id,kind,vs,body,subs,source):SC.append((id,kind,vs,body,subs,source))
schema('R598.type.valid','type_valid',['z'],VALID(Z),{'z':C},'PI203 direct term type Valid(c)')
schema('R598.type.exclude','type_exclusion',['z','t'],neg(W(Z,v('t'))),{'z':C,'t':T(C)},'PI203 direct term type on exact unary candidate T598')
schema('R598.qprefix','pv_instance',['x'],eq(Q(X),P(X,X)),{'x':C},'composition equation Qprefix598(x)=PrefixScan598(x,x)')
schema('R598.prefix.base','pv_instance',['x'],eq(P(ZERO,X),ZERO),{'x':C},'limited recursion on notation base PrefixScan598(0,x)=0')
for suffix,z in [('current',C),('parent',msp(C,ONE))]:
    schema('R598.prefix.inc.'+suffix,'pv_instance',['z','x'],imp(AND(neg(eq(Z,ZERO)),inc(Z,X)),eq(P(Z,X),S(P(msp(Z,ONE),X)))),{'z':z,'x':C},'bounded recursion on notation step, increment when previous bits all ones and before marker')
    schema('R598.prefix.keep.'+suffix,'pv_instance',['z','x'],imp(AND(neg(eq(Z,ZERO)),neg(inc(Z,X))),eq(P(Z,X),P(msp(Z,ONE),X))),{'z':z,'x':C},'bounded recursion on notation step, preserve count otherwise')
schema('R598.hi','pv_instance',['x'],eq(HI(X),BIT(X,offset(X))),{'x':C},'native first actual physical row append high bit, big-endian action field offset')
schema('R598.lo','pv_instance',['x'],eq(LO(X),BIT(X,S(offset(X)))),{'x':C},'native first actual physical row append low bit')
for suffix,j in [('hi',offset(C)),('lo',S(offset(C))),('prefix',len_(msp(C,ONE)))]:
    schema('R598.bit.range.'+suffix,'pv_instance',['x','i'],OR(eq(BIT(X,I),ZERO),eq(BIT(X,I),ONE)),{'x':C,'i':j},'Bit598 is Boolean characteristic of msp remainder mod 2')
    schema('R598.bit.decomp.'+suffix,'pv_instance',['x','i'],eq(msp(X,I),add(mul(TWO,msp(X,S(I))),BIT(X,I))),{'x':C,'i':j},'actual binary msp digit decomposition; agrees with Jeřábek mspS base axiom')
schema('R598.term.neg','pv_instance',['x'],imp(eq(HI(X),ONE),eq(T(X),YMINUS)),{'x':C},'actual conditional candidate branch high bit 1, negative one-name pair')
schema('R598.term.pos','pv_instance',['x'],imp(eq(HI(X),ZERO),eq(T(X),YPLUS)),{'x':C},'actual conditional candidate branch high bit 0, positive one-name pair')
schema('R598.good.plus','pv_instance',[],GOOD(YPLUS),{},'actual marked code of positive one-name unit with witness1; exact bounded parse/evaluation')
schema('R598.good.minus','pv_instance',[],GOOD(YMINUS),{},'actual marked code of negative one-name unit with witness0; exact bounded parse/evaluation')
schema('R598.W.def','pv_instance',['x','y'],iff(W(X,Y),AND(GOOD(Y),neg(SUCC(X,Y,RUN(X,Y))))),{'x':C,'y':T(C)},'Z32a exact W_run Boolean definition, relation presentation')
schema('R598.run.total','pv_instance',['x','y'],TRACE(X,Y,RUN(X,Y)),{'x':C,'y':T(C)},'Z32a universal canonical Run full trace theorem at original inclusive Q, conservation')
SIG={'const':['0'],'fun':{'S':1,'add':2,'mul':2,'msp':2,'len':1,'smash':2,'Bit598':2,'PrefixScan598':2,'Qprefix598':1,'FirstAppendHi598':1,'FirstAppendLo598':1,'T598':1,'Run':2},'rel':{'le':2,'Valid':1,'Good':1,'Trace':3,'Succ':3,'Wrun':2}}
basis={'schema':'pv-ground-provenance-v1','fresh':'c','signature':SIG,'schemas':{}}
records=[]
for id,kind,vs,b,sub,src in SC:
    # Exact schematic syntax and substitution recorded, not a reviewed basis.
    sch={'kind':kind,'vars':vs,'formula':b,'source':CIT+'; '+src};basis['schemas'][id]=sch
    body=substitute(b,sub);formula(body,SIG)
    records.append({'id':id,'kind':kind,'formula':body,'provenance':{'source':src,'citation':CIT,'status':'conditional','schema_id':id,'substitution':sub,'schema_sha256':digest(sch),'missing':'independently authenticated actual Cobham symbol definition/proof compilation for native predicates and the corresponding ground instance; type records conditional on that signature'}})
manifest={'schema':'pv-ground-stage-v1','records':records}
for name,obj in [('native598.json',manifest),('native598_proposed_basis.json',basis)]:
    (HERE/name).write_text(json.dumps(obj,indent=2)+'\n')
print('R598 manifest',len(records),'exact conditional records;',len(SC),'proposed universal schemas, none claimed machine-verified')
