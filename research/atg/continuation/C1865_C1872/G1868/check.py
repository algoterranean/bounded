"""Independent pinned raw CNF controls for a shared actual signed proof table.
Finite hard-pair substitute: actual base signed auth values checked by code clauses.
No SAT solver or model-theoretic transfer is assumed by this test."""
from itertools import product

ops = ('and', 'or', 'totalAnd', 'totalOr', 'swap')
states = [(False,False),(True,False),(False,True)]

def op(o,a,b):
    ap,an=a; bp,bn=b
    if o=='swap': return an,ap
    plus,minus=(ap and bp,an or bn) if o.endswith('And') or o=='and' else (ap or bp,an and bn)
    return plus and (not o.startswith('total') or ((ap or an) and (bp or bn))),minus

def below(a,b): return all(not x or y for x,y in zip(a,b))
def complete(x): return x[0]!=x[1]

# Table format: each node has active plus/minus flags; base node has
# two fixed-width actual auth data fields whose bit values are checked
# against one public canonical hard-boundary bit in the toy universe.
# The field is 3 bits, selected sign iff exact code is present; unselected
# fields are zero-filled. Internal active flags impose exact predecessor
# check by raw CNF truth rows, not by external validity precomputation.
def code(idx,sign): return (idx+1)*2 + sign + 1

def make_raw(roots, nodes, base_truth, base_available):
    # Fixed actual query header = canonical node metadata and root status.
    nextv=2*len(nodes)
    fields={}
    clauses=[]
    def row(i,s): return 2*i+s+1
    # Helpers: forbidden assignment -> literal-disjunction; normalizes
    # repeated predecessor indices (conflicting assignments impossible).
    def forbid(assign):
        if any(v==-w for v in assign for w in assign): return
        clauses.append(tuple(sorted(set(-v for v in assign))))
    for i,entry in enumerate(nodes):
        clauses.append((-row(i,0),-row(i,1)))
        if entry is None:
            for s in range(2):
                flags=row(i,s)
                vids=tuple(range(nextv+1,nextv+4));nextv+=3
                fields[i,s]=vids
                val=code(i,s)
                assert 0<val<8
                for k,v in enumerate(vids):
                    clauses.append((-flags,v if val>>k&1 else -v))
                    clauses.append((flags,-v))
                if not base_available[i] or s!=int(not base_truth[i]):
                    clauses.append((-flags,))
        else:
            o,a,b=entry
            for sa,sb in product(product((False,True),repeat=2),repeat=2):
                rs=op(o,sa,sb)
                vals=[row(j,s) if v else -row(j,s)
                      for j,t in ((a,sa),(b,sb)) for s,v in enumerate(t)]
                for s in range(2):
                    if not rs[s]: forbid([row(i,s),*vals])
    for i,s in roots: clauses.append((row(i,s),))
    return clauses,fields,nextv

def assignment(table,fields):
    truth={2*i+s+1:bool(val) for i,t in enumerate(table) for s,val in enumerate(t)}
    for (i,s),vids in fields.items():
        val=code(i,s) if table[i][s] else 0
        truth.update({v:bool(val>>k&1) for k,v in enumerate(vids)})
    return truth

def accepts(cnf,assignment):
    return all(any(assignment[abs(v)]==(v>0) for v in c) for c in cnf)

# Diamond DAG: shared node 2 referenced twice; total-or node 4
# must see both immediate signs; 5 is exact canonical tagged readout swap.
assertions=0; bits=0; positives=0; negatives=0; row_corrupt=0; strict=0
for a,b in product(states,repeat=2):
    # disjoint actual toy oracle base status (unknown=unavailable)
    truth=[a[0],b[0]]
    available=[any(a),any(b)]
    for o,p in product(ops,repeat=2):
        nodes=[None,None,(o,0,1),('swap',2,2),(p,2,3),('swap',4,4)]
        maxv=[a,b]
        for O,x,y in nodes[2:]: maxv.append(op(O,maxv[x],maxv[y]))
        assert all(sum(t)<=1 for t in maxv)
        for s in range(2):
            cnf,fields,width=make_raw([(4,s)],nodes,truth,available)
            cnfRead,fieldsRead,widthRead=make_raw([(5,1-s)],nodes,truth,available)
            bits+=sum(len(x) for x in cnf)+sum(len(x) for x in cnfRead)
            assert accepts(cnf,assignment(maxv,fields))==maxv[4][s]
            assert accepts(cnfRead,assignment(maxv,fieldsRead))==maxv[4][s]
            positives+=int(s==0 and maxv[4][s])
            negatives+=int(s==1 and maxv[4][s])
            for table in product(states,repeat=6):
                accepted=accepts(cnf,assignment(table,fields))
                # Exact checked record semantics: base record auth,
                # ordered local implication, and designated root field.
                semantic=all(below(table[i],maxv[i]) for i in (0,1))
                semantic &= all(below(table[i],op(O,table[x],table[y])) for i,(O,x,y) in enumerate(nodes[2:],2))
                semantic &= table[4][s]
                assert accepted==semantic
                if accepted:
                    assert all(below(t,m) for t,m in zip(table,maxv))
                    for (i,sign),vs in fields.items():
                        if table[i][sign]:
                            bad=assignment(table,fields);bad[vs[0]]=not bad[vs[0]]
                            assert not accepts(cnf,bad); row_corrupt+=1
                assertions+=1
        if p=='totalOr' and maxv[2]==(False,False):
            assert maxv[4]==(False,False)
        strict += int(o=='or' and op('or',a,b)[0] and not op('totalOr',a,b)[0])

assert strict
print(f'pinned CNF records={assertions:,}; root positive {positives}; root negative {negatives}; corruption rejections={row_corrupt:,}; generated clause literals={bits:,}; strict lazy/total witness differences={strict}')
print('actual toy base auth fields + root-mode readout checked for all fixtures; no full native compiler claimed')
