#!/usr/bin/env python3
"""Exact arbitrary fixed-open characteristic/finder formation and selected
paper-theorem ground-root packages. Never authenticates theoremhood by hashing."""
from pathlib import Path
import json,copy,gzip
from formation604 import formation,digest,fn as f,var as v,const as c,eq,neg,le,AND,imp,ZERO as Z,ONE as O,TWO as T,subst,term_check
from encoder597 import Encoder,validate_manifest,validate_registry,validate_manifest as validate,load_bases,formula as checkformula,dimacs,SCHEMA,OUTPUT
P=Path(__file__).resolve().parent
def read(x):return json.loads((P/x).read_text())
def write(x,obj):x.write_text(json.dumps(obj,sort_keys=True,separators=(',',':'))+'\n')
lib=copy.deepcopy(read('stream606_library.json'))
def add(d):
    codes=formation(lib)['formation_codes']
    def shape(t,ix):
        if 'var' in t:return ['arg',ix[t['var']]]
        if 'const' in t:return ['sym',codes[t['const']],[]]
        return ['sym',codes[t['fun']],[shape(a,ix) for a in t['args']]]
    if d['kind']=='term':code=digest(['term',len(d['params']),shape(d['body'],{x:i for i,x in enumerate(d['params'])})])
    else:code=digest(['rec',len(d['params'])]+[codes[d[k]] for k in ('g','h0','h1','bound')])
    for n,k in codes.items():
        if k==code:return n
    lib['symbols'].append(d)
    formation(lib)
    return d['name']
def term(n,ps,body):return add(dict(name=n,kind='term',params=ps,body=body))
def num(n):
    if not n:return Z
    if n==1:return O
    x=f('mul',T,num(n//2));return f('S',x) if n%2 else x
def fol(l,op,identity):
    x=identity
    for g in l:x=f(op,x,g)
    return x
def characteristic(A):
    if 'eq' in A:return f('Eq606',*A['eq'])
    if 'rel' in A:
        assert A['rel']=='le'
        return f('LE606',*A['args'])
    if 'bool' in A:return O if A['bool'] else Z
    if 'not' in A:return f('Not606',characteristic(A['not']))
    if 'and' in A:return fol(map(characteristic,A['and']),'mul',O)
    if 'or' in A:return fol(map(characteristic,A['or']),'Or606',Z)
    if 'implies' in A:
        a,b=map(characteristic,A['implies']);return f('Or606',f('Not606',a),b)
    if 'iff' in A:return f('Eq606',*map(characteristic,A['iff']))
    raise ValueError('no authenticated characteristic for this atom')
def finder(name,params,A):
    # A open in params plus notation argument y; arbitrary fixed literal AST.
    y,z=v('y'),v('z');xs=list(map(v,params))
    checkformula(A,True)
    chi=term(name+'A',params+['y'],characteristic(A))
    def ch(t):return f(chi,*xs,t)
    g=term(name+'G',params,Z)
    b=term(name+'B',params+['y'],y)
    hs=[]
    for bit in (0,1):
        t=f('mul',T,y)
        if bit:t=f('S',t)
        h=f('If606',f('mul',ch(y),f('Not606',ch(t))),t,z)
        hs.append(term(name+'H'+str(bit),params+['y','z'],h))
    j=add(dict(name=name+'J',kind='rec',params=params,g=g,h0=hs[0],h1=hs[1],bound=b))
    jv=f(j,*xs,y)
    def at(t):return subst(A,{**{p:v(p) for p in params},'y':t})
    root=imp(AND(at(Z),neg(at(y))),AND(neg(eq(jv,Z)),le(jv,y),at(f('msp',jv,O)),neg(at(jv))))
    return dict(params=params+['y'],A=A,chi=chi,finder=j,root=root)
# Genuine unary marked positive source Pstar(c): repeats unit x1 |c| times.
x,y,z=map(v,('x','y','z'))
bound=term('Pstar694B',['x'],f('smash',f('add',x,num(255)),num(1<<31)))
base=term('Pstar694G',['x'],Z)
b=term('Pstar694RecB',['x','y'],f(bound,x))
unit='000010100101001';unitval=sum(int(t)<<i for i,t in enumerate(unit))
h=term('Pstar694H',['x','y','z'],f('Cap606',f('add',f('mul',num(1<<15),z),num(unitval)),f(bound,x)))
rr=add(dict(name='Pstar694Repeat',kind='rec',params=['x'],g=base,h0=h,h1=h,bound=b))
nn=term('Pstar694N',['x'],f('mul',num(15),f('len',x)))
def n(x):return f(nn,x)
def pw(k):return f('PowRec606',k,f(bound,x),f(bound,x))
def add2(a,b):return f('add',a,b)
twon=f('mul',T,n(x));raw=f(rr,x,x)
packed=add2(f('Pred606',pw(n(x))),add2(f('mul',raw,pw(f('S',n(x)))),add2(pw(f('S',twon)),pw(f('S',f('S',twon))))))
star=term('Pstar694',['x'],f('If606',f('Not606',x),T,packed))
assert star=='Pstar694'
e,p,y=map(v,('e','p','y'))
A0=eq(f('CnfRec606',e,p,Z,Z,Z,Z,y),f('CnfInit606',e,p,Z,Z,Z,Z))
A1=neg(eq(f('CnfField606_0',e,p,f('Stream606',e,p,y)),f('Q606',e)))
parser=finder('Finder694Parser',['e','p'],A0)
stream=finder('Finder694Stream',['e','p'],A1)
basis=formation(lib)
write(P/'finder694_library.json',lib);write(P/'finder694_basis.json',basis)
write(P/'finder694_paper_roots.json',dict(parser=parser,stream=stream,status='paper theorems, not machine-authenticated universal proofs'))
M=read('reviewed_native618_manifest.json');reg=read('reviewed_native618_review.json')
old=read('reviewed_native618_stage/stage.json')
cc=c('c');pp=f(star,cc);yy=f('SmallClock606',cc,pp)
def record(r):
    M['records'].append(r);reg['entries'].append(dict(id=r['id'],record_sha256=digest(r),status='conditional',reviewer='R694 exact syntax/substitution only; independent review pending',note='Paper provenance or literal formed matrix; no new theoremhood authentication.'))
def root(rid,src,sigma,description):
    used=set(sigma)
    record(dict(id=rid,kind='pv_instance',formula=subst(src,sigma),provenance=dict(source=description,citation='results/R/cycle694.md; results/G/cycle687.md; results/Z/cycle689.md',status='conditional',schema_formula=src,substitution=sigma)))
def defining(rid,sid,sigma):
    sc=basis['schemas'][sid]
    record(dict(id=rid,kind='pv_instance',formula=subst(sc['formula'],sigma),provenance=dict(source=sc['source'],citation=sc['citation'],status='conditional',schema_id=sid,substitution=sigma,formation_code=sc['formation_code'])))
def inground(jdata,sigma,rid):
    root(rid,jdata['root'],sigma,'Actual open PIND transition-finder universal paper theorem, proof described in R694; not a literal formation axiom')
# Selected parser finder root + genuine local base and step grounded at actual J.
s0={'e':cc,'p':cc,'y':cc}
inground(parser,s0,'R694.parser.finder')
jp=f(parser['finder'],cc,cc,cc)
root('R694.parser.base',subst(A0,{'e':e,'p':p,'y':Z}),{'e':cc,'p':cc},'Actual n=0 parser base, genuine bound/Def2.2 base')
root('R694.parser.step',imp(subst(A0,{'e':e,'p':p,'y':f('msp',y,O)}),A0),{'e':cc,'p':cc,'y':jp},'Actual n=0 parser frozen universal step, no external iteration')
defining('R694.parser.finder.bound','J06.formation.'+parser['finder']+'.bound',s0)
# Preserve exact reviewed prefix; apply numeric type shape check separately.
def validate_all():
    ordinary=dict(schema=SCHEMA,records=[r for r in M['records'] if r['kind']=='pv_instance'])
    validate(ordinary,load_bases([P/'arithmetic596_basis.json',P/'finder694_basis.json']))
    for r in M['records']:
      if r['kind']!='pv_instance':
        assert (r['formula']==eq(f('ValidShort606',cc),O) if r['kind']=='type_valid' else r['formula']['not']['eq'][0]['fun']=='Wshort606' and r['formula']['not']['eq'][0]['args'][0]==cc and r['formula']['not']['eq'][1]==O)
    assert validate_registry(M['records'],reg,True)=='conditional'
def package(tag,cnf=False,previous=None,compress=False):
    validate_all();write(P/(tag+'_manifest.json'),M);write(P/(tag+'_review.json'),reg)
    if cnf:
        vs,cs,ts=Encoder(M['records'],previous).build()
        s=dict(schema=OUTPUT,authentication='conditional',authentication_caveat='New paper roots/formation/type extension conditional pending independent review; existing reviewed prefix retained.',manifest_sha256=digest(M),review_registry_sha256=digest(reg),records=[dict(id=r['id'],sha256=digest(r)) for r in M['records']],terms=ts,variables=vs,clauses=cs)
        out=P/(tag+'_stage');out.mkdir(exist_ok=True)
        if compress:
            with gzip.open(out/'stage.json.gz','wt',encoding='utf-8') as g: json.dump(s,g,sort_keys=True,separators=(',',':'));g.write('\n')
        else:write(out/'stage.json',s)
        (out/'stage.cnf').write_text(dimacs(s))
        print(tag,len(M['records']),'records',len(ts),'terms',len(vs),'variables',len(cs),'clauses')
        return s
    print(tag,len(M['records']),'records, exact substitutions checked; manifest only')
stage0=package('finder694_parser',True,old)
# New actual unary bad-type term and targeted stream finder; stream local step
# is ONLY true in R678's repaired model at c,Pstar(c), NOT a universal theorem.
record(dict(id='R694.exclude.Pstar',kind='type_exclusion',formula=neg(eq(f('Wshort606',cc,pp),O)),provenance=dict(source='Actual formed unary Pstar694 term; PI203 exclusion under existing Wshort paper equivalence',citation='results/R/cycle694.md; NATIVE_EQUIVALENCE_618.md',status='conditional',type_convention='formed_Wshort606_numeric')))
inground(stream,{'e':cc,'p':pp,'y':yy},'R694.stream.finder')
defining('R694.pstar.def','J06.formation.Pstar694.def',{'x':cc})
defining('R694.stream.finder.bound','J06.formation.'+stream['finder']+'.bound',{'e':cc,'p':pp,'y':yy})
package('finder694_stream',True,stage0,True)
print('R694',len(lib['symbols']),'symbols',len(basis['schemas']),'literal formation schemas. No theorem authentication or SAT claim.')
