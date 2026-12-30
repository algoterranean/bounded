from pathlib import Path
import sys,random,itertools
base=Path(__file__).resolve().parents[2]
sys.path[:0]=[str(base/'C2537_C2544/R2537'),str(base/'C2537_C2544/D2538')]
import native_prefix as R
import ef_signed as E
def gate_rows(op,u,v,z):
    if op=='and': return [(-z,u),(-z,v),(z,-u,-v)]
    return [(-u,z),(-v,z),(-z,u,v)]
def norm(rows):return [tuple(sorted(set(c))) for c in rows]
def build(n,gates):
    w=n+len(gates)
    rows=[(-i,i+w) for i in range(1,n+1)]
    for j,(op,u,v) in enumerate(gates,n+1):
        assert 1<=u<j and 1<=v<j
        rows+=gate_rows(op,u,v,j)+gate_rows(op,u+w,v+w,j+w)
    rows.extend([(w,),(-2*w,)])
    return norm(rows),w
def produce(n,gates):
    rows,w=build(n,gates)
    er=R.ER(rows,2*w)
    for j in range(n+1,w+1): er.rup((-j,j+w))
    er.rup(())
    rec,end=R.expand(er,er.idx[()])
    proof=R.encode_proof(rec,end)
    raw=R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
    assert R.check_er_native(raw,proof)
    ef=E.convert(raw,proof)
    assert E.check_ef(raw,ef) and not E.check_ef(raw,ef[:-1])
    return len(raw),len(proof),len(ef),len(rec)
def ev(n,gates,x):
    bits=[None]+list(x)
    for op,u,v in gates:bits.append(bits[u] and bits[v] if op=='and' else bits[u] or bits[v])
    return bits[-1]
def unit_conflict_circuit(cnf,m):
    # first 2m inputs correspond to literal forced-value flags true/false
    # use AND/OR and shared zero/one flags where needed. No fixed constants
    # needed for nonempty clause toy. Build conflict flag after m*2 rounds.
    gates=[]
    def new(op,a,b):
        gates.append((op,a,b));return 2*m+len(gates)
    def fold(op,xs):return __import__('functools').reduce(lambda a,b:new(op,a,b),xs)
    flags={(i,b):2*i+1+int(b) for i in range(m) for b in (False,True)}
    for _ in range(2*m):
        add={s:[z] for s,z in flags.items()}
        for c in cnf:
            for l in c:
                other=[flags[abs(q)-1,q<0] for q in c if q!=l]
                if other:add[abs(l)-1,l>0].append(fold('and',other))
        flags={s:fold('or',ls) for s,ls in add.items()}
    conflicts=[new('and',flags[i,False],flags[i,True]) for i in range(m)]
    conflicts +=[fold('and',[flags[abs(l)-1,l<0] for l in c]) for c in cnf]
    fold('or',conflicts)
    return 2*m,gates
def main():
    rng=random.Random(2774);cases=0
    for n in range(2,5):
        for q in range(1,10):
            gates=[]
            for j in range(n+1,n+q+1):gates.append((rng.choice(('and','or')),rng.randrange(1,j),rng.randrange(1,j)))
            for x in itertools.product((False,True),repeat=n):
                for y in itertools.product((False,True),repeat=n):
                    if all(a<=b for a,b in zip(x,y)):
                        assert ev(n,gates,x)<=ev(n,gates,y);cases+=1
            raw,er,ef,steps=produce(n,gates)
    print(f'{cases} literal monotone circuit ordered input comparisons; 27 actual native ER/EF monotonicity certificates and tamper rejects.')
    cnf=[(1,2),(-1,-2)]
    n,gates=unit_conflict_circuit(cnf,2)
    for w in itertools.product((False,True),repeat=2):
        flags=[b==w[i] for i in range(2) for b in (False,True)]
        val=all(any(w[abs(l)-1]==(l>0) for l in c) for c in cnf)
        assert ev(n,gates,flags)==(not val)
    raw,er,ef,steps=produce(n,gates)
    print(f'Actual synchronous unit-conflict circuit {len(gates)} gates; verified native order proof raw {raw}, ER {er} bits/{steps} records, EF {ef} bits; all full assignment signs exact.')
if __name__=='__main__':main()

def terminal_proof(cnf,m):
    assert all(len(c)>=2 and len(set(c))==len(c) for c in cnf)
    gates=[];events=[]
    def new(op,a,b):
        gates.append((op,a,b));return 2*m+len(gates)
    def fold(op,xs):return __import__('functools').reduce(lambda a,b:new(op,a,b),xs)
    flags={(i,b):2*i+1+int(b) for i in range(m) for b in (False,True)}
    for _ in range(2*m):
        add={s:[z] for s,z in flags.items()}
        for c in cnf:
            for l in c:
                other=[flags[abs(q)-1,q<0] for q in c if q!=l]
                g=fold('and',other)
                events.append((g,(abs(l)-1,l>0)))
                add[abs(l)-1,l>0].append(g)
        flags={s:fold('or',ls) for s,ls in add.items()}
        events.extend((z,s) for s,z in flags.items())
    conflict=[new('and',flags[i,False],flags[i,True]) for i in range(m)]
    conflict +=[fold('and',[flags[abs(l)-1,l<0] for l in c]) for c in cnf]
    out=fold('or',conflict)
    w=2*m+len(gates)
    assign=lambda i,b: (w+i+1) if b else -(w+i+1)
    rows=[tuple(assign(abs(l)-1,l>0) for l in c) for c in cnf]
    for i in range(m):
        for b in (False,True):
            flag=2*i+1+int(b);v=assign(i,b)
            rows += [(-flag,v),(flag,-v)]
    for j,(op,u,v) in enumerate(gates,2*m+1):rows+=gate_rows(op,u,v,j)
    rows.append((out,))
    rows=norm(rows)
    er=R.ER(rows,w+m)
    for z,(i,b) in events:er.rup((-z,assign(i,b)))
    for c in conflict:er.rup((-c,))
    er.rup(())
    rec,end=R.expand(er,er.idx[()]);proof=R.encode_proof(rec,end)
    raw=R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in rows])
    assert R.check_er_native(raw,proof)
    ef=E.convert(raw,proof);assert E.check_ef(raw,ef)
    return len(raw),len(proof),len(ef),len(rec)

if __name__=='__main__':
    raw,er,ef,steps=terminal_proof([(1,2),(-1,-2)],2)
    print(f'Actual terminal local no-conflict certificate (symbolic satisfying assignment): raw {raw}, ER {er} bits/{steps} records, EF {ef} bits.')
    bad=[(1,2),(1,-2),(-1,2),(-1,-2)]
    assert all(not all(any(w[abs(l)-1]==(l>0) for l in c) for c in bad) for w in itertools.product((False,True),repeat=2))
    n,gs=unit_conflict_circuit(bad,2);assert not ev(n,gs,[False]*n)
    print('Explicit four binary clauses UNSAT yet root detector accepts (all assignment flags absent).')

def compose_original(cnf,m):
    """ER extension-gate proof of original F, with parent all flags zero
    and child flags symbolic assignment literals. No Tseitin clauses
    added as external assumptions: every gate is a fresh ER extension."""
    er=R.ER(cnf,m)
    def lit(i,b):return i+1 if b else -(i+1)
    def order(p):er.rup((-p[0],p[1]))
    def pair(op,a,b):
        fn=er.And if op=='and' else er.Or
        p=(fn(a[0],b[0]),fn(a[1],b[1]));order(p);return p
    def fold(op,xs):
        return __import__('functools').reduce(lambda a,b:pair(op,a,b),xs,
              (er.true,er.true) if op=='and' else (er.false,er.false))
    flags={(i,b):(er.false,lit(i,b)) for i in range(m) for b in (False,True)}
    for s,p in flags.items():order(p);er.rup((-p[1],lit(*s)))
    for _ in range(2*m):
        add={s:[p] for s,p in flags.items()}
        for c in cnf:
            for l in c:
                g=fold('and',[flags[abs(q)-1,q<0] for q in c if q!=l])
                er.rup((-g[1],l));add[abs(l)-1,l>0].append(g)
        flags={s:fold('or',ls) for s,ls in add.items()}
        for s,p in flags.items():er.rup((-p[1],lit(*s)))
    conflicts=[pair('and',flags[i,False],flags[i,True]) for i in range(m)]
    conflicts +=[fold('and',[flags[abs(l)-1,l<0] for l in c]) for c in cnf]
    for p in conflicts:er.rup((-p[1],))
    out=fold('or',conflicts)
    assert out[0]==er.true,'parent does not detect contradiction; cannot derive refutation by this route'
    er.rup((out[0],));er.rup((-out[1],));order(out);er.rup(())
    rec,end=R.expand(er,er.idx[()]);proof=R.encode_proof(rec,end)
    raw=R.raw([tuple((abs(l)-1,int(l>0)) for l in c) for c in cnf])
    assert R.check_er_native(raw,proof)
    ef=E.convert(raw,proof);assert E.check_ef(raw,ef) and not E.check_ef(raw,ef[:-1])
    return len(raw),len(proof),len(ef),len(rec)
if __name__=='__main__':
    for m in (2,3,5):
        cnf=[(1,)]+[(-i,i+1) for i in range(1,m)]+[(-m,)]
        raw,er,ef,steps=compose_original(cnf,m)
        print(f'Original {m}-variable unit-chain refutation, actual fresh ER extensions: raw {raw}, ER {er} bits/{steps} records, EF {ef} bits; original raw checker accepts.')
