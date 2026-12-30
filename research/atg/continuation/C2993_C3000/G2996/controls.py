"""Actual independent factor instance compensation examples and proof components."""
from pathlib import Path
import itertools,collections,math,sys,tempfile,json,io,contextlib
base=Path(__file__).resolve().parents[2]
p=base/'C2985_C2992/G2988/controls.py';ns={'__file__':str(p)}
exec(p.read_text().split('B=guard15()')[0],ns)
ctx=ns['ctx'];Q,N,packet,legal=(ctx[k] for k in ('Q','N','packet','legal'))
B=ns['guard15']();G=[[(0,True),(0,False)]]+B.rows
F=[[(0,False),(0,True)]]+B.rows
raw=N.encode_formula(F);other=N.encode_formula(G)
w=B.lift(((3,5),));assert N.raw_verify(raw,w) and N.raw_verify(other,w)
# Independent hidden partition h=21, target y=15. Fixture factors known
# only to exercise the two reductions; no empirical security statement.
hidden=21;visible=[1,21]
cnt=collections.Counter()
# Visible case: pi=1 and lambda actual constant valid target witness.
# Split case: pi=7 divides h but not in B; lambda dummy, implication vacuous.
# Invalid case: pi=1 and lambda dummy: genuine counterexample law.
for proj,lam,expected in [(1,w,True),(7,(),True),(1,(),False)]:
    sound=(hidden%proj==0 and (proj not in visible or N.raw_verify(raw,lam)))
    assert sound==expected
    if not sound:cnt['bad_law']+=1;continue
    found=next((lam for a in visible if N.raw_verify(raw,lam)),None)
    if found is not None:
        assert math.gcd(sum(int(x)<<j for j,x in enumerate(found[:4])),15)==3
        cnt['target_factor']+=1
    else:
        assert proj not in visible and math.gcd(proj,hidden)==7
        cnt['hidden_factor']+=1
# An actual checked proof component for the visible compensation case:
# fixing lambda's complete bits and asserting that a source clause fails
# must refute. Selector OR plus ALL literal-falsifying links, no extension.
sys.path.insert(0,str(base/'recovery_20261230/R'))
from er_charge import ER,canon
from check_er import check
n=len(w);signed=[tuple((i+1 if b else -(i+1)) for i,b in c) for c in F]
rows=[(i+1 if v else -(i+1),) for i,v in enumerate(w)]
sels=list(range(n+1,n+1+len(signed)));rows.append(tuple(sels))
for s,c in zip(sels,signed):rows.extend((-s,-l) for l in c)
E=ER.__new__(ER);E.n=E.input_n=sels[-1];E.cnf=[canon(c) for c in rows];E.db=[]
E.occ=collections.defaultdict(list);E.units=[];E.idx={};E.rec=[];E.stats=collections.defaultdict(int);E.gates={}
for c in E.cnf:E.add(c)
for s in sels:E.rup((-s,))
end=E.rup(())
with tempfile.TemporaryDirectory() as td:
    from pathlib import Path
    a=Path(td)/'proof.json';b=Path(td)/'expanded.json'
    a.write_text(json.dumps({'format':'ER-RUP-v1','n_input':E.n,'cnf':E.cnf,'proof':E.rec,'terminal':end,'target':[]}))
    buf=io.StringIO()
    with contextlib.redirect_stdout(buf):check(a,b)
    print(buf.getvalue().replace(str(a),'proof.json').replace(str(b),'expanded.json'),end='')
cnt['constant_lift_proof_records']=len(E.rec)
# Actual public h,y encoded in unreachable rows; initial F_y NO dummy,
# equivalent later G_y YES reveals genuine target factor, repeat NO fails.
payload=tuple(bool(int(c)) for c in bin(hidden)[2:]+bin(15)[2:])
ctx['code'],ctx['parsed']=ctx['literal_code'](payload)
assert ctx['payload'](ctx['parsed'])==payload
first=packet(raw);later=packet(other,w)
assert not first.yes and later.yes and legal(raw,first,()) and legal(other,later,())
real=tuple(Q.unmark(later.assignment));assert N.raw_verify(raw,real)
assert not legal(raw,first,real)
cnt['actual_NO_dummy']=1;cnt['actual_YES']=1;cnt['repeat_NO_failure']=1
print('target raw bits',len(raw),'actual physical elapsed',first.t,later.t,'gate vars',B.n)
print(dict(cnt))
