#!/usr/bin/env python3
"""L692 fixed finite H, literal universal open matrices (paper consequences)."""
from pathlib import Path
import json
from formation604 import var as v,fn as f,eq,le,neg,imp,AND,ZERO as Z,ONE as O,TWO as T
P=Path(__file__).resolve().parent
def OR(*xs):return {'or':list(xs)}
def iff(x,y):return {'iff':[x,y]}
def lt(x,y):return AND(le(x,y),neg(eq(x,y)))
x,y,z,j,u=map(v,'xyzju')
S=lambda a:f('S',a);add=lambda a,b:f('add',a,b);mul=lambda a,b:f('mul',a,b)
half=lambda a:f('msp',a,O);L=lambda a:f('len',a)
msp=lambda a,b:f('msp',a,b);p=f('smash',x,O)
H={}
def put(n,ps,g,group):
    cites={
     'semiring':'Jeřábek 2006 Appendix Lemmas A.3–A.4 pp.14–15, §3; L692 §1',
     'length':'Jeřábek 2006 Def2.1 and Appendix A.4; L612 §1; E605; L692 §1',
     'singleton':'Jeřábek 2006 Lemmas 3.1(i),(iii),(viii), 3.3(v),(vi); L692 §1',
     'helper':'L612 actual formed helper proof; L692 §1'
    }
    H['H702.'+n]=dict(kind='pv_instance',vars=list(ps),formula=g,source='L692 finite H paper theorem: '+cites[group],citation='results/L/cycle692.md; results/L/cycle612.md; https://users.math.cas.cz/~jerabek/papers/t02.pdf',proof_status='paper theorem; independent review of this serialization pending')
for n,g,ps in [
 ('add_comm',eq(add(x,y),add(y,x)),'xy'),('add_assoc',eq(add(add(x,y),z),add(x,add(y,z))),'xyz'),
 ('mul_comm',eq(mul(x,y),mul(y,x)),'xy'),('mul_assoc',eq(mul(mul(x,y),z),mul(x,mul(y,z))),'xyz'),
 ('add_zero',eq(add(x,Z),x),'x'),('mul_one',eq(mul(x,O),x),'x'),('mul_zero',eq(mul(x,Z),Z),'x'),
 ('distrib',eq(mul(x,add(y,z)),add(mul(x,y),mul(x,z))),'xyz'),
 ('succ_add1',eq(S(x),add(x,O)),'x'),('succ_nonzero',neg(eq(Z,S(x))),'x'),
 ('succ_inj',imp(eq(S(x),S(y)),eq(x,y)),'xy'),
 ('le_reflex',le(x,x),'x'),('le_antisym',imp(AND(le(x,y),le(y,x)),eq(x,y)),'xy'),
 ('le_trans',imp(AND(le(x,y),le(y,z)),le(x,z)),'xyz'),('le_total',OR(le(x,y),le(y,x)),'xy'),
 ('nonnegative',le(Z,x),'x'),('discrete',iff(lt(x,y),le(S(x),y)),'xy'),
 ('add_le',imp(le(x,y),le(add(x,z),add(y,z))),'xyz'),
 ('add_lt',imp(lt(x,y),lt(add(x,z),add(y,z))),'xyz')
]:put(n,ps,g,'semiring')
for n,g,ps in [
 ('parity',OR(eq(x,mul(T,half(x))),eq(x,S(mul(T,half(x))))),'x'),
 ('half_even',eq(half(mul(T,u)),u),'u'),('half_odd',eq(half(S(mul(T,u))),u),'u'),
 ('len_even',imp(neg(eq(u,Z)),eq(L(mul(T,u)),S(L(u)))),'u'),
 ('len_odd',eq(L(S(mul(T,u))),S(L(u))),'u'),
 ('len_zero',eq(L(Z),Z),''),('len_zero_only',imp(eq(L(x),Z),eq(x,Z)),'x')
]:put(n,ps,g,'length')
for n,g,ps in [
 ('singleton_above',lt(x,p),'x'),('singleton_top',eq(msp(p,L(x)),O),'x'),
 ('singleton_even_below',imp(lt(j,L(x)),eq(msp(p,j),mul(T,msp(p,S(j))))),'xj')
]:put(n,ps,g,'singleton')
for n,g,ps in [
 ('not0',eq(f('Not606',Z),O),''),
 ('not_nonzero',imp(neg(eq(x,Z)),eq(f('Not606',x),Z)),'x'),
 ('eq_yes',imp(eq(x,y),eq(f('Eq606',x,y),O)),'xy'),
 ('eq_no',imp(neg(eq(x,y)),eq(f('Eq606',x,y),Z)),'xy'),
 ('le_yes',imp(le(x,y),eq(f('LE606',x,y),O)),'xy'),
 ('le_no',imp(neg(le(x,y)),eq(f('LE606',x,y),Z)),'xy'),
 ('if0',eq(f('If606',Z,x,y),y),'xy'),('if1',eq(f('If606',O,x,y),x),'xy'),
 ('cap_x',imp(le(x,y),eq(f('Cap606',x,y),x)),'xy'),
 ('cap_y',imp(lt(y,x),eq(f('Cap606',x,y),y)),'xy'),
 ('pred0',eq(f('Pred606',Z),Z),''),
 ('pred_nonzero',imp(neg(eq(x,Z)),eq(S(f('Pred606',x)),x)),'x')
]:put(n,ps,g,'helper')
if __name__=='__main__':
 (P/'h702_basis.json').write_text(json.dumps(H,indent=2,sort_keys=True)+'\n')
 print('R702 fixed H:',len(H),'literal paper theorem matrices')
