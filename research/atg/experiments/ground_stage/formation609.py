"""Independent source-rule audit of finite Def.2.2 formation libraries.
Reconstructs exact guarded source matrices; no acceptance of arbitrary proof
records or unguarded recurrence. Uses only prior declared functions.
"""
from copy import deepcopy
from provenance601 import term,require,substitute
from basis601 import basis,var,con,op,eq,le,neg,conj,imp
def app(name,args):return op(name,*args) if args else con(name)
def rule_entry(vs,f):return (vs,f)

def schemas(lib):
    require(lib['schema']=='pv-formation-604-v1','library version')
    sig=deepcopy(basis()['signature']); out={}
    for d in lib['symbols']:
        name=d['name'];ps=d['params'];kind=d['kind']
        require(isinstance(name,str) and name and name!='c' and name not in sig['const'] and name not in sig['fun'] and name not in sig['rel'],'new symbol name')
        require(len(ps)==len(set(ps)) and all(isinstance(p,str) for p in ps),'parameters')
        a=list(map(var,ps));arity=len(a)
        def add(suffix,vs,f):
            out['J06.formation.'+name+'.'+suffix]=rule_entry(vs,f)
        if kind=='term':
            require(set(d)=={'name','params','kind','body'},'term declaration fields')
            term(d['body'],sig,set(ps))
            add('def',ps,eq(app(name,a),d['body']))
        elif kind=='rec':
            require(set(d)=={'name','params','kind','g','h0','h1','bound'},'rec fields')
            require(not ({'y','z'}&set(ps)),'rec binder collision')
            for k,n in [('g',arity),('h0',arity+2),('h1',arity+2),('bound',arity+1)]:
                f=d[k];require(sig['fun'].get(f,-1)==n or (f in sig['const'] and n==0),'prior constituent arity')
            y=var('y');zero=con('0');one=op('S',zero);two=op('S',one)
            def b(t):return app(d['bound'],a+[t])
            def f(t):return app(name,a+[t])
            def h(k):return app(d[k],a+[y,f(y)])
            g=app(d['g'],a)
            even=op('mul',two,y);odd=op('S',even)
            add('bound',ps+['y'],le(f(y),b(y)))
            add('base',ps,imp(le(g,b(zero)),eq(f(zero),g)))
            add('even',ps+['y'],imp(conj(neg(eq(y,zero)),le(h('h0'),b(even))),eq(f(even),h('h0'))))
            add('odd',ps+['y'],imp(le(h('h1'),b(odd)),eq(f(odd),h('h1'))))
            arity+=1
        else:raise ValueError('unknown source formation')
        if arity:sig['fun'][name]=arity
        else:sig['const'].append(name)
    return sig,out

def compare(lib,declared,manifest):
    sig,ss=schemas(lib)
    require(sig==declared['signature'] or (set(sig['const'])==set(declared['signature']['const']) and sig['fun']==declared['signature']['fun'] and sig['rel']==declared['signature']['rel']),'signature differs')
    ds=declared['schemas']
    require(set(ss)==set(ds),'formation schema set differs')
    for i,(vs,f) in ss.items():require(vs==ds[i]['vars'] and f==ds[i]['formula'],'literal source matrix differs: '+i)
    for r in manifest['records']:
        p=r['provenance'];vs,f=ss[p['schema_id']];s=p['substitution']
        require(set(s)==set(vs),'substitution domain')
        for t in s.values():term(t,sig)
        require(r['formula']==substitute(f,s),'not a source instance')
        require(r['kind']=='pv_instance' and p['status']=='reviewed','not ordinary formation record')
    return {'declarations':len(lib['symbols']),'schemas':len(ss),'ground_records':len(manifest['records'])}

if __name__=='__main__':
    import json,sys
    if len(sys.argv)==4:
        print(compare(*(json.load(open(x)) for x in sys.argv[1:])))
    else:
        # L604 producer is invoked only to obtain the data under test, not
        # trusted to reconstruct its own source matrices in this audit.
        import formation604
        lib=formation604.helper_library()
        b,m=formation604.ground(lib,formation604.bit_requests(con('c'),con('0')))
        print(compare(lib,b,m))
        d=deepcopy(b);k='J06.formation.LSBRec604.even'
        d['schemas'][k]['formula']=d['schemas'][k]['formula']['implies'][1]
        try:compare(lib,d,m)
        except ValueError as e:print('REJECT unguarded even equation:',e)
        else:raise AssertionError('unguarded even equation accepted')
