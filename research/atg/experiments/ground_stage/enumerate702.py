#!/usr/bin/env python3
"""Fair explicit paper-U source/ground enumerator. No theorem proof checker."""
from pathlib import Path
import json,copy,itertools,gzip,argparse
from formation604 import formation,digest,fn as f,var as v,const as c,eq,neg,le,AND,imp,ZERO as Z,ONE as O,TWO as T,subst,term_check
from encoder597 import canon,formula,validate_manifest,validate_registry,SCHEMA,OUTPUT,Encoder,dimacs
from h702 import H
P=Path(__file__).resolve().parent
def read(n):return json.loads((P/n).read_text())
def write(n,x):(P/n).write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
def compositions(n,k):
    if k==0:
        if n==0:yield ()
    elif n>=k:
        for a in range(1,n-k+2):
            for b in compositions(n-a,k-1):yield (a,)+b
def cross(factories):
    if not factories:yield ();return
    for x in factories[0]():
        for rest in cross(factories[1:]):yield (x,)+rest
def exact_terms(sig,vs,n,ground=False):
    if n==1:
        for a in sig['const']:yield c(a)
        if ground and 'c' not in sig['const']:yield c('c')
        for a in vs:yield v(a)
    if n<2:return
    for a,k in sig['fun'].items():
        for sizes in compositions(n-1,k):
            for xs in cross([lambda s=s:exact_terms(sig,vs,s,ground) for s in sizes]):
                yield f(a,*xs)
def terms(sig,vs,n,ground=False):
    for i in range(1,n+1):yield from exact_terms(sig,vs,i,ground)
def exact_open(sig,vs,n):
    if n==1:
        yield {'bool':False};yield {'bool':True}
    for p,q in compositions(n-1,2):
        for x,y in cross([lambda:exact_terms(sig,vs,p),lambda:exact_terms(sig,vs,q)]):
            yield eq(x,y);yield le(x,y)
    if n>1:
        for A in exact_open(sig,vs,n-1):yield neg(A)
    for p,q in compositions(n-1,2):
        for A,B in cross([lambda:exact_open(sig,vs,p),lambda:exact_open(sig,vs,q)]):
            for op in ('and','or','implies','iff'):yield {op:[A,B]}
    # Literal n-ary AND/OR abbreviations too; binary grammar already sufficient.
    for k in range(3,n):
        for sizes in compositions(n-1,k):
            for As in cross([lambda s=s:exact_open(sig,vs,s) for s in sizes]):
                yield {'and':list(As)};yield {'or':list(As)}
def characteristic(A):
    if 'eq'in A:return f('Eq606',*A['eq'])
    if 'rel'in A:
        assert A['rel']=='le';return f('LE606',*A['args'])
    if 'bool'in A:return O if A['bool'] else Z
    if 'not'in A:return f('Not606',characteristic(A['not']))
    if 'and'in A or 'or'in A:
        op='and' if 'and'in A else 'or';q=O if op=='and' else Z
        for a in A[op]:q=f('mul' if op=='and' else 'Or606',q,characteristic(a))
        return q
    if 'implies'in A:
        a,b=map(characteristic,A['implies']);return f('Or606',f('Not606',a),b)
    if 'iff'in A:return f('Eq606',*map(characteristic,A['iff']))
    raise ValueError('unexpected atom')
class U:
 def __init__(self):
    self.lib=read('finder694_library.json');self.b=formation(self.lib)
    self.schemas={**read('arithmetic596_basis.json')['schemas'],**H,**self.b['schemas']}
    self.man=read('finder694_stream_manifest.json');self.reg=read('finder694_stream_review.json')
    self.record_keys={self.key(r):r['id'] for r in self.man['records']}
    self.tasks=[];self.events=[];self.finders={}
    # Selected R694 paper theorem sources: source roots are literal T_A instances
    # (base and parser frozen-step are redundant paper consequences).
    pr=read('finder694_paper_roots.json')
    for tag in ('parser','stream'):
        d=pr[tag];self.register_T(d['root'],d['params'],d['finder'],'R694 selected source theorem')
 def key(self,r):
    if r['kind']=='pv_instance':
      p=r['provenance']
      if 'schema_id' in p and 'substitution' in p:return ('source',p['schema_id'],canon(p['substitution']))
      if 'schema_formula' in p and 'substitution' in p:return ('paper',digest(p['schema_formula']),canon(p['substitution']))
    return (r['kind'],canon(r['formula']))
 def refresh(self):
    self.b=formation(self.lib);self.schemas.update(self.b['schemas'])
 def add(self,d):
    codes=self.b['formation_codes']
    def shape(t,ix):
        if 'var'in t:return ['arg',ix[t['var']]]
        if 'const'in t:return ['sym',codes[t['const']],[]]
        return ['sym',codes[t['fun']],[shape(a,ix) for a in t['args']]]
    if d['kind']=='term':code=digest(['term',len(d['params']),shape(d['body'],{p:i for i,p in enumerate(d['params'])})])
    else:code=digest(['rec',len(d['params'])]+[codes[d[k]] for k in ('g','h0','h1','bound')])
    for n,h in codes.items():
        if h==code:return n
    d={**d,'name':'u702_'+code}
    self.lib['symbols'].append(d);self.refresh()
    assert self.b['formation_codes'][d['name']]==code
    self.events.append(('formation',d['name']))
    return d['name']
 def term(self,ps,body):return self.add(dict(kind='term',params=ps,body=body))
 def register_T(self,root,ps,j,source):
    sid='U702.T.'+digest(dict(vars=ps,formula=root))
    if sid not in self.schemas:
      self.schemas[sid]=dict(kind='pv_instance',vars=ps,formula=root,source='G687/Z689/L692 actual open-PIND transition-finder paper theorem; '+source,citation='results/G/cycle687.md; results/Z/cycle689.md; results/L/cycle692.md',proof_status='paper theorem; not machine authenticated',finder=j)
      self.events.append(('finder_root',sid))
    return sid
 def finder(self,ps,A):
    # ps free parameters, y distinguished. Reserved parameter name z avoided.
    akey=canon([ps,A])
    if akey in self.finders:return self.finders[akey]
    formula(A,True);xs=list(map(v,ps));y,z=v('y'),v('z')
    chi=self.term(ps+['y'],characteristic(A))
    def ch(t):return f(chi,*xs,t)
    g=self.term(ps,Z);b=self.term(ps+['y'],y)
    hs=[]
    for t in (f('mul',T,y),f('S',f('mul',T,y))):
      hs.append(self.term(ps+['y','z'],f('If606',f('mul',ch(y),f('Not606',ch(t))),t,z)))
    j=self.add(dict(kind='rec',params=ps,g=g,h0=hs[0],h1=hs[1],bound=b))
    jt=f(j,*xs,y)
    def at(t):return subst(A,{**{p:v(p) for p in ps},'y':t})
    root=imp(AND(at(Z),neg(at(y))),AND(neg(eq(jt,Z)),le(jt,y),at(f('msp',jt,O)),neg(at(jt))))
    sid=self.register_T(root,ps+['y'],j,'effective fixed-open syntax compiler')
    self.finders[akey]=sid
    return sid
 def append(self,r):
    key=self.key(r)
    if key in self.record_keys:return False
    self.record_keys[key]=r['id'];self.man['records'].append(r)
    self.reg['entries'].append(dict(id=r['id'],record_sha256=digest(r),status='conditional',reviewer='R702 exact formation/source AST and literal substitution; paper source provenance, independent registration pending',note='No machine theoremhood authentication'))
    self.events.append(('record',r['id']))
    return True
 def ground(self,sid,sigma):
    sc=self.schemas[sid];assert set(sigma)==set(sc['vars'])
    for t in sigma.values():term_check(t,set(),self.b['signature'],allow_c=True)
    mat=subst(sc['formula'],sigma)
    return self.append(dict(id='U702.g.'+digest([sid,sigma]),kind='pv_instance',formula=mat,provenance=dict(source=sc['source'],citation=sc['citation'],status='conditional',schema_id=sid,schema_formula=sc['formula'],substitution=sigma,proof_status=sc.get('proof_status','literal actual prior-formation/base axiom, independent registration pending'))))
 def exclude(self,t):
    term_check(t,set(),self.b['signature'],allow_c=True)
    return self.append(dict(id='U702.type.'+digest(t),kind='type_exclusion',formula=neg(eq(f('Wshort606',c('c'),t),O)),provenance=dict(source='PI203 literal all-term bad type; existing Cycle618 paper equivalence',citation='NATIVE_EQUIVALENCE_618.md; results/L/cycle692.md',status='conditional',type_convention='formed_Wshort606_numeric')))
 def iter_decl(self,sig,r):
    for a in range(r+1):
      ps=['a'+str(i) for i in range(a)]
      for t in terms(sig,ps,r):yield ('decl',dict(kind='term',params=ps,body=t))
      by=lambda k:[n for n,A in sig['fun'].items() if A==k]+(sig['const'] if k==0 else [])
      for g,h0,h1,b in itertools.product(by(a),by(a+2),by(a+2),by(a+1)):
        yield ('decl',dict(kind='rec',params=ps,g=g,h0=h0,h1=h1,bound=b))
 def iter_formula(self,sig,r):
    for a in range(r+1):
      ps=['a'+str(i) for i in range(a)]
      for n in range(1,r+1):
        for A in exact_open(sig,ps+['y'],n):yield ('finder',ps,A)
 def iter_type(self,sig,r):
    for t in terms(sig,[],r,True):yield ('exclusion',t)
 def iter_ground(self,sig,schemas,r):
    for sid,vs in schemas:
      for xs in cross([lambda:terms(sig,[],r,True) for _ in vs]):
        yield ('ground',sid,dict(zip(vs,xs)))
 def tick(self,r):
    # All iterators finite, over immutable snapshots, but are serviced diagonally.
    sig=copy.deepcopy(self.b['signature']);roots=[(k,tuple(v['vars'])) for k,v in self.schemas.items()]
    self.tasks.extend([self.iter_decl(sig,r),self.iter_formula(sig,r),self.iter_type(sig,r),self.iter_ground(sig,roots,r)])
    live=[]
    for it in self.tasks:
      try:e=next(it)
      except StopIteration:continue
      live.append(it)
      if e[0]=='decl':self.add(e[1])
      elif e[0]=='finder':self.finder(e[1],e[2])
      elif e[0]=='exclusion':self.exclude(e[1])
      else:self.ground(e[1],e[2])
    self.tasks=live
 def verify(self):
    ordinary=dict(schema=SCHEMA,records=[r for r in self.man['records'] if r['kind']=='pv_instance'])
    validate_manifest(ordinary,self.schemas)
    for sid,sc in self.schemas.items():
      formula(sc['formula'],True)
      # arity-check every term in source matrices against current exact signature.
      def walk(A):
        if 'eq'in A:
          for t in A['eq']:term_check(t,set(sc['vars']),self.b['signature'])
        elif 'rel'in A:
          assert A['rel']=='le' and len(A['args'])==2
          for t in A['args']:term_check(t,set(sc['vars']),self.b['signature'])
        elif 'not'in A:walk(A['not'])
        elif 'bool'in A:pass
        else:
          for C in next(iter(A.values())):walk(C)
      walk(sc['formula'])
    for r in self.man['records']:
      if r['kind']=='type_valid':assert r['formula']==eq(f('ValidShort606',c('c')),O)
      if r['kind']=='type_exclusion':
        lhs,rhs=r['formula']['not']['eq'];assert rhs==O and lhs['fun']=='Wshort606' and lhs['args'][0]==c('c')
        term_check(lhs['args'][1],set(),self.b['signature'],True)
    assert validate_registry(self.man['records'],self.reg,True)=='conditional'
 def save(self,tag):
    self.verify()
    write(tag+'_library.json',self.lib);write(tag+'_source_basis.json',dict(schema='pv-ground-provenance-v1',signature=self.b['signature'],schemas=self.schemas))
    write(tag+'_manifest.json',self.man);write(tag+'_review.json',self.reg);write(tag+'_events.json',self.events)

def main():
 ap=argparse.ArgumentParser();ap.add_argument('--rounds',type=int,default=3);ap.add_argument('--tag',default='u702_prefix');ap.add_argument('--cnf',action='store_true');ap.add_argument('--encoded-prefix',type=int,default=None);a=ap.parse_args()
 u=U();prior=copy.deepcopy(u.man['records'])
 # Deterministic finite demonstration before fair scheduling: one instance of
 # every actual finite H matrix, all-at-c, and nontrivial generated open A.
 for sid,sc in H.items():u.ground(sid,{x:c('c') for x in sc['vars']})
 # Genuine open predicate with explicit y and parameter; proves transitions on
 # actual marked validity, not a standalone opaque toy relation.
 e,y=v('a0'),v('y');A=imp(le(y,e),eq(f('ValidShort606',y),O))
 sid=u.finder(['a0'],A);u.ground(sid,{'a0':c('c'),'y':c('c')})
 # Ground an actual generated finder literal bound, separate from its paper theorem.
 u.ground('J06.formation.'+u.schemas[sid]['finder']+'.bound',{'a0':c('c'),'y':c('c')})
 # Type of a formed actual unary term; seed already includes Pstar(c).
 u.exclude(f('Pred606',c('c')))
 u.save(a.tag+'_initial')
 before=copy.deepcopy(u.man['records'])
 for r in range(1,a.rounds+1):u.tick(r)
 assert u.man['records'][:len(before)]==before and before[:len(prior)]==prior
 u.save(a.tag)
 print('R702',len(prior),'preserved initial records;',len(u.lib['symbols']),'formed symbols;',len(u.schemas),'source schemas;',len(u.man['records']),'ground records;',len(u.tasks),'live fair task iterators; no theorem authentication or stage-SAT claim.')
 if a.cnf or a.encoded_prefix is not None:
    m=u.man;rg=u.reg
    if a.encoded_prefix is not None:
      assert len(prior)<=a.encoded_prefix<=len(m['records'])
      m=dict(schema=SCHEMA,records=m['records'][:a.encoded_prefix]);ri={r['id'] for r in m['records']}
      rg=dict(schema=rg['schema'],entries=[r for r in rg['entries'] if r['id'] in ri])
      write(a.tag+'_encoded_manifest.json',m);write(a.tag+'_encoded_review.json',rg)
    # This may be large since E597 emits all equality triples. Optional only.
    with gzip.open(P/'finder694_stream_stage/stage.json.gz','rt') as g:old=json.load(g)
    vs,cs,ts=Encoder(m['records'],old).build()
    stage=dict(schema=OUTPUT,authentication='conditional',authentication_caveat='Paper source roots and finite selected prefix only.',manifest_sha256=digest(m),review_registry_sha256=digest(rg),records=[dict(id=r['id'],sha256=digest(r)) for r in m['records']],variables=vs,clauses=cs,terms=ts)
    with gzip.open(P/(a.tag+'_stage.json.gz'),'wt') as g:json.dump(stage,g,separators=(',',':'))
    (P/(a.tag+'_stage.cnf')).write_text(dimacs(stage))
    print('stage',len(ts),'terms',len(vs),'vars',len(cs),'clauses')
if __name__=='__main__':main()
