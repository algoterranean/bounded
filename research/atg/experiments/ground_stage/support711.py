"""Exact support witness for actual compressed 30-record R702 prefix."""
import argparse,gzip,hashlib,itertools,json,struct
from pathlib import Path
from collections import Counter
from solve602 import parse,check
P=Path(__file__).resolve().parent
META=P/'u702_prefix_stage.json.gz'; CNF=P/'u702_prefix_stage.cnf'
MAN=P/'u702_prefix_encoded_manifest.json'; REG=P/'u702_prefix_encoded_review.json'
MODEL=P/'u702_prefix_model710.json'; OUT=P/'u702_prefix_g711_support.json'
def canon(x):return json.dumps(x,sort_keys=True,separators=(',',':'),ensure_ascii=False)
def digest(x):return hashlib.sha256(canon(x).encode()).hexdigest()
def sha(p):return hashlib.sha256(p.read_bytes()).hexdigest()

class Read:
    # Top-level array streaming: never load entire compressed metadata at once.
    def __init__(self,p):self.f=gzip.open(p,'rt');self.s='';self.i=0;self.eof=False;self.dec=json.JSONDecoder()
    def fill(self):
        self.s=self.s[self.i:];self.i=0
        t=self.f.read(1<<20);self.s+=t
        if not t:self.eof=True
    def ws(self):
        while True:
            while self.i<len(self.s) and self.s[self.i].isspace():self.i+=1
            if self.i<len(self.s):return self.s[self.i]
            if self.eof:raise ValueError('unexpected eof')
            self.fill()
    def expect(self,c):
        if self.ws()!=c:raise ValueError('expected '+c)
        self.i+=1
    def val(self):
        self.ws()
        while True:
            try:
                v,j=self.dec.raw_decode(self.s,self.i)
                if j==len(self.s) and not self.eof:self.fill();continue
                self.i=j;return v
            except json.JSONDecodeError:
                if self.eof:raise
                self.fill()
    def entries(self):
        self.expect('{')
        while True:
            if self.ws()=='}':self.i+=1;break
            k=self.val();self.expect(':')
            if self.ws()=='[':
                self.expect('[')
                while self.ws()!=']':
                    yield k,self.val()
                    if self.ws()==',':self.i+=1
                    elif self.ws()!=']':raise ValueError('array delimiter')
                self.expect(']')
            else:yield k,self.val()
            if self.ws()==',':self.i+=1
            elif self.ws()!='}':raise ValueError('top delimiter')
        self.f.close()

def load():
    raw,n,C=parse(CNF);mode=json.loads(MODEL.read_text());a=mode['values']
    assert n==3360 and len(C)==256355 and mode['dimacs_sha256']==hashlib.sha256(raw).hexdigest()
    assert check(n,C,a)==len(C)
    M=json.loads(MAN.read_text());registry=json.loads(REG.read_text())
    assert len(M['records'])==30
    selected={'R694.stream.finder','R694.stream.finder.bound'}
    F={r['id']:r['formula'] for r in M['records'] if r['id'] in selected};assert set(F)==selected
    keys=set()
    def visit(f):
        keys.add(canon(f))
        if 'not' in f:visit(f['not'])
        for k in ('and','or','implies','iff'):
            for t in f.get(k,[]):visit(t)
    for f in F.values():visit(f)
    meta={};arrays={'records':[],'variables':[],'terms':[]};local=[];cid=0
    for k,v in Read(META).entries():
        if k=='clauses':
            cid+=1;assert v['id']==cid and tuple(v['lits'])==C[cid-1] and v['provenance']['kind']
            z=v['provenance']
            if (z['kind']=='root' and z['record_id'] in selected) or (z['kind']=='definition' and canon(z['formula']) in keys):local.append(v)
        elif k in arrays:arrays[k].append(v)
        else:meta[k]=v
    assert cid==len(C)
    assert meta['authentication']=='conditional' and meta['manifest_sha256']==digest(M) and meta['review_registry_sha256']==digest(registry)
    assert [r['id'] for r in arrays['records']]==[r['id'] for r in M['records']]
    assert [r['sha256'] for r in arrays['records']]==[digest(r) for r in M['records']]
    vs=arrays['variables'];assert [v['id'] for v in vs]==list(range(1,n+1))
    binding={'metadata_gzip_sha256':sha(META),'dimacs_sha256':sha(CNF),'model_sha256':sha(MODEL),
             'manifest_sha256_raw':sha(MAN),'authentication':meta['authentication']}
    return C,a,M,arrays,local,F,binding

def quotient(a,M,S):
    eq={};rel={};gates=[]
    for v in S['variables']:
        b=a[v['id']-1];k=v['kind']
        if k=='equality':
            key=tuple(sorted(map(canon,v['terms'])));assert key not in eq;eq[key]=b
        elif k=='relation':rel[canon(v['formula'])]=b
        else:
            assert k=='gate';gates.append((v['formula'],b))
    def E(x,y):return eq[tuple(sorted((canon(x),canon(y))))]
    def ev(f):
        if 'eq'in f:return E(*f['eq'])
        if 'rel'in f:return rel[canon(f)]
        k=next(iter(f))
        if k=='bool':return f[k]
        if k=='not':return not ev(f[k])
        q=list(map(ev,f[k]))
        if k=='and':return all(q)
        if k=='or':return any(q)
        if k=='implies':return not q[0] or q[1]
        if k=='iff':return q[0]==q[1]
        raise ValueError(k)
    ts=S['terms'];root={canon(t):canon(t) for t in ts}
    def find(x):
        while root[x]!=x:root[x]=root[root[x]];x=root[x]
        return x
    for (x,y),b in eq.items():
        if b:root[find(x)]=find(y)
    assert len(eq)==len(ts)*(len(ts)+1)//2
    for (x,y),b in eq.items():assert b==(find(x)==find(y))
    funs={};rels={}
    for t in ts:
        if 'fun'in t:
            k=t['fun'],tuple(find(canon(x)) for x in t['args'])
            val=find(canon(t));assert funs.setdefault(k,val)==val
    for key,b in rel.items():
        f=json.loads(key);k=f['rel'],tuple(find(canon(x)) for x in f['args']);assert rels.setdefault(k,b)==b
    for f,b in gates:assert ev(f)==b
    for r in M['records']:assert ev(r['formula']),r['id']
    return {'terms':len(ts),'classes':len(set(map(find,root))),'function_keys':len(funs),'relation_keys':len(rels),
            'gates':len(gates),'roots':len(M['records'])}

def normalize(C,a):
    a=list(a);h=hashlib.sha256();count=0;gates=0
    def emit(lits,cid,j,k):
        nonlocal count
        assert any(a[abs(l)-1]==(l>0) for l in lits)
        # Canonical signed integers + original clause ID, gate step and kind.
        h.update(struct.pack('>IIII',cid,j,k,len(lits)))
        for l in lits:h.update(struct.pack('>i',l))
        count+=1
    for cid,c in enumerate(C,1):
        assert c;prev=c[0]
        for j,l in enumerate(c[1:],1):
            z=len(a)+1;a.append(a[abs(prev)-1]==(prev>0) or a[abs(l)-1]==(l>0))
            emit([-z,prev,l],cid,j,0);emit([z,-prev],cid,j,1);emit([z,-l],cid,j,2)
            prev=z;gates+=1
        emit([prev],cid,len(c),3)
    return {'gates':gates,'vars':len(a),'clauses':count,'roots':len(C),'normalized_provenance_hash':h.hexdigest(),
            'assignment_bits':''.join('1' if x else '0' for x in a)}

def local_projection(local,F,vs,a):
    V=sorted({abs(l) for r in local for l in r['lits']});ix={v:i for i,v in enumerate(V)}
    assert len(V)<=22
    # Direct full valuation enumeration of this literal clause projection, not
    # just assignments to its presumed independent leaf atoms.
    C=[(sum(1<<ix[l] for l in r['lits'] if l>0),sum(1<<ix[-l] for l in r['lits'] if l<0)) for r in local]
    U=(1<<len(V))-1
    models=[x for x in range(U+1) if all((x&p) or ((U^x)&n) for p,n in C)]
    assert models
    F0=F['R694.stream.finder'];A0=F0['implies'][0]['and'][0];Ay=F0['implies'][0]['and'][1]['not'];con=F0['implies'][1]['and']
    def ref(f):
        for v in vs:
            if 'eq'in f and v['kind']=='equality' and sorted(v['terms'],key=canon)==sorted(f['eq'],key=canon):return v['id']
            if v['kind'] in ('relation','gate') and v['formula']==f:return v['id']
        raise ValueError('formula absent')
    A,B=ref(A0),ref(Ay);Z=[ref(f) for f in con]
    def on(x,v):return bool(x>>ix[v]&1)
    cond=[x for x in models if on(x,A) and not on(x,B)]
    assert len(V)==17 and len(local)==27 and len(models)==49 and len(cond)==1 and all(all(on(x,z) for z in Z) for x in cond)
    K=max(len(r['lits']) for r in local);assert K<=5
    tables={}
    for j in range(K+1):
        for I in itertools.combinations(range(len(V)),j):
            mask=sum(1<<i for i in I);tables[mask]=Counter(x&mask for x in models)
    checks=0
    for u,tab in tables.items():
        assert sum(tab.values())==len(models)
        for j in range(u.bit_length()):
            if not u>>j&1:continue
            v=u^(1<<j);t=Counter()
            for x,w in tab.items():t[x&v]+=w
            assert t==tables[v];checks+=1
    # actual root/definition scope constraints each supported
    for (p,n),r in zip(C,local):
        scope=p|n
        assert all((x&p) or ((U^x)&n) for x in tables[scope])
    return {'clause_ids':[r['id'] for r in local],'variables':V,'models':models,'denominator':len(models),'order':K,
            'scope_count':len(tables),'marginal_checks':checks,
            'A0':A,'Ay':B,'consequent_ids':Z,'conditional_models':cond,
            'full_model_values':{str(v):a[v-1] for v in [A,B,*Z]},
            'marginals':{str(U):dict(t) for U,t in tables.items()}}

def main():
    p=argparse.ArgumentParser();p.add_argument('mode',choices=['solve','verify']);a=p.parse_args()
    C,v,M,S,L,F,b=load();Q=quotient(v,M,S);B=normalize(C,v);T=local_projection(L,F,S['variables'],v)
    assert (Q['terms'],Q['classes'],Q['function_keys'],Q['relation_keys'],Q['gates'],Q['roots'])==(81,62,79,8,31,30)
    assert (B['gates'],B['vars'],B['clauses'],B['roots'])==(512476,515836,1793783,256355)
    assert (T['scope_count'],T['marginal_checks'])==(9402,42789)
    out={'schema':'g711-prefix-support-v1','binding':b,'quotient':Q,'singleton_binary_normalization':B,'stream_finder_projection':T}
    if a.mode=='solve':OUT.write_text(canon(out)+'\n')
    else:assert json.loads(OUT.read_text())==json.loads(canon(out))
    print(canon({'mode':a.mode,'quotient':Q,'normalized':{k:w for k,w in B.items() if k!='assignment_bits'},
                 'projection':{k:w for k,w in T.items() if k not in ('marginals','models','conditional_models')},
                 'projection_models':len(T['models']),'conditioned_models':len(T['conditional_models'])}))
if __name__=='__main__':main()
