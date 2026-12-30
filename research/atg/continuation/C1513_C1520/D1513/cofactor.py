"""Source-DAG cofactoring/provenance for L1469-style selector mixing.
Masks are frozen opaque expressions; only term data branches recursively
cofactored. Native finite-menu example chosen before dynamic controls."""
from dataclasses import dataclass
from itertools import product
from pathlib import Path
import importlib.util, sys, random, json
HERE=Path(__file__).resolve().parent
native_path=HERE.parents[1]/"C1201"/"native_wrapper1130.py"
spec=importlib.util.spec_from_file_location("native_wrapper1130",native_path)
N=importlib.util.module_from_spec(spec);sys.modules[spec.name]=N;spec.loader.exec_module(N)
@dataclass(frozen=True)
class T:
    tag:str
    name:object
    args:tuple=()
def atom(n):return T("atom",n)
def app(f,*xs):return T("app",f,tuple(xs))
def sel(b,x,y):return T("sel",b,(x,y))
def cofactor(t,b,c):
    if t.tag=="atom":return t
    if t.tag=="sel" and t.name==b:return cofactor(t.args[0 if c else 1],b,c)
    return T(t.tag,t.name,tuple(cofactor(x,b,c) for x in t.args))
def masks(t):
    return ({t.name} if t.tag=="sel" else set())|set().union(*(masks(x) for x in t.args))
def clean(t,static_atoms,static_ops):
    if t.tag=="atom":return t.name in static_atoms
    if t.tag=="app" and t.name not in static_ops:return False
    return all(clean(x,static_atoms,static_ops) for x in t.args)
def expand(t,bs):
    if not bs:return t
    b,*tail=bs
    return sel(b,expand(cofactor(t,b,True),tail),expand(cofactor(t,b,False),tail))
def leaves(t,bs):
    if not bs:return [t]
    b,*tail=bs
    return leaves(cofactor(t,b,True),tail)+leaves(cofactor(t,b,False),tail)
def ev(t,A,F,M,select):
    if t.tag=="atom":return A[t.name]
    if t.tag=="app":return F[t.name](*[ev(x,A,F,M,select) for x in t.args])
    return select(M[t.name],*(ev(x,A,F,M,select) for x in t.args))
def native_menu(t,A,F):
    bs=sorted(masks(t))
    assert clean(t,set(A),set(F))
    ls=leaves(t,bs)
    assert all(not masks(x) and clean(x,set(A),set(F)) for x in ls)
    return sorted(set(ev(x,A,F,{},lambda *_:None) for x in ls))

# Nonpure selector mixing algebra: product of four finite coordinate
# algebras; arbitrary old and fresh s maps pointwise, masks mixed.
rng=random.Random(1513)
d=4;q=3
ops={}
for name,k in (("f",2),("g",3),("s",1)):
    tables=[{a:rng.randrange(q) for a in product(range(q),repeat=k)} for _ in range(d)]
    ops[name]=lambda *xs,t=tables:tuple(t[j][tuple(x[j] for x in xs)] for j in range(d))
atoms={j:tuple(rng.randrange(q) for _ in range(d)) for j in range(5)}
def choose(b,x,y):return tuple(x[i] if b[i] else y[i] for i in range(d))
def randterm(n):
    if n==0:return atom(rng.randrange(5))
    k=rng.randrange(4)
    if k==0:return sel(rng.randrange(4),randterm(n-1),randterm(n-1))
    name,ar=(("f",2),("g",3),("s",1))[k-1]
    return app(name,*[randterm(n-1) for _ in range(ar)])
mixed=0
for _ in range(300):
    t=randterm(rng.randrange(1,5))
    bs=sorted(masks(t));M={i:tuple(rng.randrange(2) for _ in range(d)) for i in bs}
    assert ev(t,atoms,ops,M,choose)==ev(expand(t,bs),atoms,ops,M,choose)
    for b in bs:
        x=ev(cofactor(t,b,True),atoms,ops,M,choose);y=ev(cofactor(t,b,False),atoms,ops,M,choose)
        assert ev(t,atoms,ops,M,choose)==choose(M[b],x,y)
        mixed+=1

# Actual source finite formula menu from syntax before dynamic mask
# evaluation. Raw CNF fragments are original pinned encoder outputs.
pos=N.encode_formula([[(0,1)]])
neg=N.encode_formula([[(0,0)]])
empty=N.encode_formula([[]])
taut=N.encode_formula([[(0,1),(0,0)]])
A={"pos":pos,"neg":neg,"empty":empty,"taut":taut,"blank":()}
F={"cat":lambda a,b:a+b,"mark":lambda a:a+(1,),"rev":lambda a:a[::-1]}
# Shared mask 0 reused at two data sites, another two masks read source.
# Old operations are arbitrary here; reverse twice is just one example.
formula=app("mark",app("cat",sel(0,atom("pos"),atom("empty")),
    app("rev",app("rev",app("cat",sel(1,atom("neg"),atom("taut")),
                       sel(0,sel(2,atom("blank"),atom("pos")),atom("blank")))))))
menu=native_menu(formula,A,F)
assert all(x[-1]==1 for x in menu)
# Negative provenance control: a fresh s application or an explicit
# code atom in DATA position is not licensed by opaque-mask theorem.
assert not clean(app("s",atom("taut")),set(A),set(F))
assert not clean(sel(0,atom("pos"),atom("code")),set(A),set(F))
# Shared-mask absorption removes a dynamic data branch which appears
# in unreduced syntax but cannot be chosen consistently.
dead=sel(0,sel(0,atom("pos"),app("s",atom("taut"))),atom("empty"))
assert not clean(dead,set(A),set(F))
assert all(clean(x,set(A),set(F)) for x in leaves(dead,[0]))
assert set(leaves(dead,[0]))=={atom("pos"),atom("empty")}

# Truth-classify entire finite menu plus initial tautology before masks.
menu=sorted(set(menu+[taut+(1,)]))
table={}
for key in menu:
    raw=key[:-1]
    witnesses=[a for n in range(2) for a in product(range(2),repeat=n) if N.raw_verify(raw,a)]
    table[key]=witnesses[0] if witnesses else None
# Actual original native truth-classifier DFA built from menu positive
# keys, independent of later code-sensitive mask values.
trie=[{}];accept=set()
for key,w in table.items():
    if w is None:continue
    s=0
    for b in key[:-1]:
        if b not in trie[s]:trie[s][b]=len(trie);trie.append({})
        s=trie[s][b]
    accept.add(s)
sink=len(trie);trie.append({});qstate=len(trie)
def row(s,a,w):
    if a==0:dest=0;im=2
    elif a==3:dest=qstate if s in accept else qstate+1;im=1
    else:dest=trie[s].get(a-1,sink);im=2
    return N.Row(dest,(0,)*5+(im,)+(1,)*5)
rows=tuple(row(s,a,w) for s in range(qstate) for a in range(4) for w in product(range(3),repeat=5))
E=N.serialize(rows,qstate,5)
assert N.parse(E,5)==(qstate,rows)
def actual(s,a,w):return rows[N.scan_index(s,a,w)]
def run(key):
    raw=key[:-1];M=N.Machine(raw,5,qstate,actual)
    physical=[]
    while M.s<qstate:
        physical.append((M.s,M.h,*M.head));M.step()
    physical.append((M.s,M.h,*M.head))
    assert M.t==len(raw)+2
    ans=M.s==qstate
    assert ans==(table[key] is not None)
    if ans:assert N.raw_verify(raw,table[key])
    return ans,physical,table[key]
yes,history,witness=run(taut+(1,))
assert yes and witness is not None
# Actual mask observations: full serialized code scan, prior actual
# state/cursor path and prior separate genuine witness. They are
# deliberately dynamic and were not needed when computing menu.
M={0:sum(E)%2,1:sum(sum(c) for c in history)%2,2:witness[0]}
selected=ev(formula,A,F,M,lambda b,x,y:x if b else y)
assert selected in menu
ans,his,w=run(selected)
for bits in product((0,1),repeat=3):
    key=ev(formula,A,F,dict(enumerate(bits)),lambda b,x,y:x if b else y)
    assert key in menu
    run(key)
print(f"300 mixed-algebra expression controls; {mixed} single-mask cofactor identities")
print(f"actual static menu {len(menu)} distinct keys, {sum(x is not None for x in table.values())} SAT; q={qstate}, rows={len(rows)}, actual serialized-code and full prior-run masks {M}, selected verdict={ans}")
print("eight mask settings verified on one actual same DFA; dynamic DATA provenance rejected")
out={"static_menu":["".join(map(str,k)) for k in menu],"actual_code_state_count":qstate,
     "actual_code_word_length":len(E),"actual_mask_values":M,
     "selected_formula":"".join(map(str,selected)),"selected_verdict":ans}
(HERE/"cofactor_model.json").write_text(json.dumps(out,indent=2)+"\n")
