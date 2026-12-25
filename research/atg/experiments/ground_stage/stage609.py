"""Independent manifest→ground-CNF audit, no encoder import.
Checks exact literal root, congruence/equality closure and gate equivalence on
declared finite terms. Source authenticity remains a separate provenance gate.
"""
import json,itertools,collections,sys
from pathlib import Path
from provenance601 import canonical,digest,require

def sorted_ast(xs):return sorted(xs,key=canonical)
def pair(a,b):return tuple(sorted((canonical(a),canonical(b))))
def clause_key(xs):return frozenset(xs)
def args(t):return t.get('args',[])
def sym(t):return t.get('fun',t.get('const'))

def audit(manifest,stage,previous=None,*,proof_only=False):
    records=manifest['records']
    require(stage['manifest_sha256']==digest(manifest),'manifest hash')
    require(stage['records']==[{'id':r['id'],'sha256':digest(r)} for r in records],'record hash/order')
    if proof_only:
        require(stage['authentication']=='proof-only','proof context marker')
    else:
        statuses={r['provenance']['status'] for r in records}
        require(stage['authentication']==('conditional' if 'conditional' in statuses else 'externally_reviewed'),'review status')
    terms={};rel={};gates={}
    def walkt(t):
        terms[canonical(t)]=t
        for a in args(t):walkt(a)
    def walkf(f):
        if 'eq' in f:
            for t in f['eq']:walkt(t)
        elif 'rel' in f:
            rel[canonical(f)]=f
            for t in f['args']:walkt(t)
        else:
            gates[canonical(f)]=f
            for g in children(f):walkf(g)
    def children(f):
        if 'bool' in f:return []
        if 'not' in f:return [f['not']]
        return next(iter(f.values()))
    walkt({'const':'c'});walkt({'const':'0'})
    for r in records:walkf(r['formula'])
    tt=sorted_ast(terms.values());rr=sorted_ast(rel.values())
    require(stage['terms']==tt,'incorrect term/subterm closure')
    va=stage['variables'];cs=stage['clauses']
    require([v['id'] for v in va]==list(range(1,len(va)+1)),'variable IDs')
    require([v['id'] for v in cs]==list(range(1,len(cs)+1)),'clause IDs')
    ev={};rv={};gv={}
    for v in va:
        k=v['kind'];i=v['id']
        fields={kk:vv for kk,vv in v.items() if kk not in ('kind','id','key')}
        require(v['key']==canonical([k,fields]),'variable key')
        if k=='equality':
            key=pair(*v['terms']);require(key not in ev,'duplicate equality');ev[key]=i
        elif k=='relation':
            key=canonical(v['formula']);require(key not in rv,'duplicate relation');rv[key]=i
        elif k=='gate':
            key=canonical(v['formula']);require(key not in gv,'duplicate gate');gv[key]=i
        else:raise ValueError('unexpected variable kind')
    require(set(ev)=={pair(a,b) for a,b in itertools.combinations_with_replacement(tt,2)},'equality variable closure')
    require(set(rv)==set(rel),'relation variable closure')
    require(set(gv)==set(gates),'gate variable closure')
    def E(a,b):return ev[pair(a,b)]
    def R(f):return rv[canonical(f)]
    def F(f):
        if 'eq' in f:return E(*f['eq'])
        if 'rel' in f:return R(f)
        return gv[canonical(f)]
    expected={}
    def add(p,lits):
        key=canonical(p)
        require(key not in expected,'independent expected duplicate provenance')
        expected[key]=clause_key(lits)
    for t in tt:add({'kind':'eq_reflexive','term':t},[E(t,t)])
    for group in itertools.combinations(tt,3):
        for middle in group:
            a,c=(t for t in group if t!=middle)
            # Encoder uses either orientation of the endpoints; the clause
            # is the same. Canonical endpoints sorted since stage order is sorted.
            add({'kind':'eq_transitive','path':[a,middle,c]},[-E(a,middle),-E(middle,c),E(a,c)])
    for a,b in itertools.combinations(tt,2):
        if 'fun' in a and 'fun' in b and sym(a)==sym(b):
            require(len(args(a))==len(args(b)),'function arity inconsistency')
            add({'kind':'function_congruence','symbol':sym(a),'applications':[a,b]},
                [E(a,b)]+[-E(x,y) for x,y in zip(args(a),args(b))])
    for a,b in itertools.permutations(rr,2):
        if a['rel']==b['rel']:
            require(len(args(a))==len(args(b)),'relation arity inconsistency')
            add({'kind':'relation_congruence','symbol':a['rel'],'from_atom':a,'to_atom':b},
                [-R(a),R(b)]+[-E(x,y) for x,y in zip(args(a),args(b))])
    for r in records:
        add({'kind':'root','record_id':r['id'],'record_kind':r['kind'],'record_sha256':digest(r)},[F(r['formula'])])
    actual={};defs=collections.defaultdict(list)
    for cr in cs:
        p=cr['provenance'];k=cr['key']
        require(k==canonical(p) and k not in actual,'clause provenance key')
        ls=cr['lits']
        require(all(type(v) is int and 1<=abs(v)<=len(va) for v in ls),'bad literal')
        require(len(ls)==len(set(ls)),'duplicate literal')
        actual[k]=clause_key(ls)
        if p['kind']=='definition':
            f=p['formula'];key=canonical(f)
            require(key in gates and p['rule']==next(iter(f)),'gate metadata')
            defs[key].append((p['index'],ls))
    require(set(defs)==set(gates),'missing gate definitions')
    # Distinct local variable IDs handle repeated operand aliases correctly.
    def evalgate(f,valuation):
        op=next(iter(f))
        xs=[valuation[F(g)] for g in children(f)]
        if op=='bool':return f['bool']
        if op=='not':return not xs[0]
        if op=='and':return all(xs)
        if op=='or':return any(xs)
        if op=='implies':return not xs[0] or xs[1]
        if op=='iff':return xs[0]==xs[1]
        raise ValueError(op)
    for key,f in gates.items():
        dc=defs[key];gg=F(f);xs={F(g) for g in children(f)}|{gg}
        require(len(xs)<=15,'gate local truth audit beyond bounded scope')
        require(sorted(i for i,_ in dc)==list(range(len(dc))),'gate clause index coverage')
        for i,ls in dc:
            require(all(abs(v) in xs for v in ls),'definition references off-gate var')
            p={'kind':'definition','formula':f,'rule':next(iter(f)),'index':i}
            add(p,ls)
        for bits in itertools.product((False,True),repeat=len(xs)):
            val=dict(zip(sorted(xs),bits))
            clause_sat=all(any(val[abs(v)]==(v>0) for v in ls) for _,ls in dc)
            require(clause_sat==(val[gg]==evalgate(f,val)),'gate definition inequivalence')
    require(expected==actual,'literal equality/congruence/root clauses differ')
    if previous is not None:
        require(stage['variables'][:len(previous['variables'])]==previous['variables'],'old variable prefix changed')
        require(stage['clauses'][:len(previous['clauses'])]==previous['clauses'],'old clause prefix changed')
    return {'terms':len(tt),'variables':len(va),'clauses':len(cs),'gates':len(gates),'provenance_counts':dict(collections.Counter(c['provenance']['kind'] for c in cs))}

if __name__=='__main__':
    mp,sp,*prev=sys.argv[1:]
    print(audit(json.load(open(mp)),json.load(open(sp)),json.load(open(prev[0])) if prev else None))
