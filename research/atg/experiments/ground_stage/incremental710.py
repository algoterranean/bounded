#!/usr/bin/env python3
"""Exact E597 incremental source-stage streaming delta, avoiding retained new clause ASTs."""
from pathlib import Path
import json,gzip,itertools,hashlib,argparse,shutil,gc
from encoder597 import Encoder,canon,digest,C,ZERO,OUTPUT
from solve602 import parse
P=Path(__file__).resolve().parent
def read(p):
    p=Path(p)
    if p.suffix=='.gz':
        with gzip.open(p,'rt') as g:return json.load(g)
    return json.loads(p.read_text())
def write(p,x):p.write_text(json.dumps(x,sort_keys=True,separators=(',',':'))+'\n')
class Delta(Encoder):
    def __init__(self,rs,old,emit):
        super().__init__(rs,dict(schema=OUTPUT,records=old['records'],variables=old['variables'],clauses=[]))
        self.variables=dict(self.prevvars)
        self.nextclause=(len(old['clauses']) if 'clauses'in old else old['old_clause_count']+old['new_clause_count'])+1
        self.oldn=self.nextclause-1;self.emit=emit
        self.oldterms={canon(t) for t in old['terms']}
        self.oldrels={canon(v['formula']) for v in old['variables'] if v['kind']=='relation'}
    def clause(self,lits,kind,**meta):
        # Caller enumerates ONLY genuinely new clauses, in E597's exact order.
        pr=dict(kind=kind,**meta);k=canon(pr)
        row=dict(id=self.nextclause,key=k,lits=list(dict.fromkeys(lits)),provenance=pr)
        self.nextclause+=1;self.emit(row)
    def run(self):
        self.remember_term(C);self.remember_term(ZERO)
        for r in self.rs:self.collect(r['formula'])
        ts=[self.terms[k] for k in sorted(self.terms)]
        assert self.oldterms<=set(self.terms)
        new=lambda t:canon(t) not in self.oldterms
        for a,b in itertools.combinations_with_replacement(ts,2):self.eq(a,b)
        for f in sorted(self.relations.values(),key=canon):self.rel(f)
        for a in ts:
            if new(a):self.clause([self.eq(a,a)],'eq_reflexive',term=a)
        for a,b,c in itertools.combinations(ts,3):
            if not(new(a) or new(b) or new(c)):continue
            for x,y,z in ((a,b,c),(a,c,b),(b,a,c)):
                self.clause([-self.eq(x,y),-self.eq(y,z),self.eq(x,z)],'eq_transitive',path=[x,y,z])
        groups={}
        for t in ts:
            if 'fun'in t:groups.setdefault(t['fun'],[]).append(t)
        for name,terms in sorted(groups.items()):
            for a,b in itertools.combinations(terms,2):
                if not(new(a) or new(b)):continue
                self.clause([-self.eq(x,y) for x,y in zip(a['args'],b['args'])]+[self.eq(a,b)],'function_congruence',symbol=name,applications=[a,b])
        groups={}
        for f in sorted(self.relations.values(),key=canon):groups.setdefault(f['rel'],[]).append(f)
        for name,fs in sorted(groups.items()):
            for a,b in itertools.combinations(fs,2):
                if canon(a) in self.oldrels and canon(b) in self.oldrels:continue
                ante=[self.eq(x,y) for x,y in zip(a['args'],b['args'])]
                for p,q in ((a,b),(b,a)):
                    self.clause([-v for v in ante]+[-self.rel(p),self.rel(q)],'relation_congruence',symbol=name,from_atom=p,to_atom=q)
        # Initial old gate records are already populated; new gate creation
        # calls the original E597 gate method, which emits its exact clauses.
        for r in self.rs[self.old_records:]:
            g=self.gate(r['formula'])
            self.clause([g],'root',record_id=r['id'],record_kind=r['kind'],record_sha256=digest(r))
        vs=sorted(self.variables.values(),key=lambda r:r['id'])
        assert [v['id'] for v in vs]==list(range(1,len(vs)+1))
        return ts,vs
def generate(oldmeta,oldcnf,manifest,registry,count,out):
    old=read(oldmeta);M=read(manifest);rg=read(registry)
    rs=M['records'][:count];ids={r['id'] for r in rs}
    M=dict(schema=M['schema'],records=rs);rg=dict(schema=rg['schema'],entries=[r for r in rg['entries'] if r['id'] in ids])
    oldraw,n,oc=parse(oldcnf)
    assert n==len(old['variables'])
    if 'clauses'in old:
      assert len(oc)==len(old['clauses']) and all(r['id']==i+1 and tuple(r['lits'])==oc[i] for i,r in enumerate(old['clauses']))
    else:
      assert len(oc)==old['old_clause_count']+old['new_clause_count'] and hashlib.sha256(oldraw).hexdigest()==old['dimacs_sha256']
    assert old['records']==[dict(id=r['id'],sha256=digest(r)) for r in rs[:len(old['records'])]]
    out.mkdir(exist_ok=True)
    oldcount=len(oc); oldvars=old['variables'];oldrecordcount=len(old['records'])
    tmp=out/'body.tmp'
    with open(tmp,'w') as body,gzip.open(out/'delta_clauses.jsonl.gz','wt') as delta:
      for row in oc:body.write(' '.join(map(str,(*row,0)))+'\n')
      def emit(row):
        body.write(' '.join(map(str,row['lits']+[0]))+'\n')
        delta.write(json.dumps(row,separators=(',',':'),sort_keys=True)+'\n')
      D=Delta(rs,old,emit);D.old_records=oldrecordcount
      # Compact state no longer requires old clause ASTs or old DIMACS tuple list.
      del old,oc;gc.collect()
      ts,vs=D.run();m=D.nextclause-1
    with open(out/'stage.cnf','wb') as fd,open(tmp,'rb') as src:
      fd.write(f'p cnf {len(vs)} {m}\n'.encode());shutil.copyfileobj(src,fd)
    tmp.unlink()
    assert vs[:len(oldvars)]==oldvars
    write(out/'manifest.json',M);write(out/'review.json',rg)
    write(out/'delta_manifest.json',dict(schema='R710-E597-incremental-delta-v1',authentication='conditional',parent_metadata=str(oldmeta),parent_dimacs_sha256=hashlib.sha256(oldraw).hexdigest(),old_clause_count=oldcount,new_clause_count=m-oldcount,manifest_sha256=digest(M),review_registry_sha256=digest(rg),records=[dict(id=r['id'],sha256=digest(r)) for r in rs],terms=ts,variables=vs,dimacs_sha256=hashlib.sha256((out/'stage.cnf').read_bytes()).hexdigest(),scope='Actual E597 stable-ID full clause stream; old metadata retained by parent+SHA, all appended clause metadata in ordered gzip JSONL. No proof authentication.'))
    print(count,'records',len(ts),'terms',len(vs),'vars',m,'clauses;',m-oldcount,'new. SHA',hashlib.sha256((out/'stage.cnf').read_bytes()).hexdigest())
def main():
    ap=argparse.ArgumentParser();ap.add_argument('--old-meta',required=True);ap.add_argument('--old-cnf',required=True);ap.add_argument('--manifest',required=True);ap.add_argument('--review',required=True);ap.add_argument('--count',type=int,required=True);ap.add_argument('--out',required=True);a=ap.parse_args()
    generate(a.old_meta,a.old_cnf,a.manifest,a.review,a.count,Path(a.out))
if __name__=='__main__':main()
