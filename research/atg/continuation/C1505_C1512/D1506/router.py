"""Source-specific ordinary equality proof-DAG violation routing.
Reads actual ROOT1503 native candidate flags, not a synthetic SAT table.
Proof example uses the corresponding old equation fragment; generic
routing theorem works for every syntactically valid equality derivation."""
from dataclasses import dataclass
from itertools import product
from collections import defaultdict
from pathlib import Path
import ast, argparse, json, re
HERE=Path(__file__).resolve().parent
parser=argparse.ArgumentParser()
parser.add_argument("--source-log",type=Path,default=HERE.parents[1]/"C1497_C1504"/"ROOT1503"/"NativeMoment.log")
parser.add_argument("--output",type=Path,default=HERE/"proof_router_model.json")
args=parser.parse_args()
logs=args.source_log.read_text().strip()
actual=ast.literal_eval(re.sub(r"\b(true|false)\b",lambda m:m.group().title(),logs))
assert len(actual)==4 and all(r[2] and not r[4] for r in actual)

@dataclass(frozen=True)
class Rule:
    lhs:tuple
    rhs:tuple
    kind:str
    children:tuple=()

Z=("0",);O=("1",);A=("a",);B=("b",);AB=("and",A,B);ZZ=("and",Z,Z)
# A=0, B=0 and AB=1 are selected ground equations whose truth table
# equals the actual fixture Q checks. The identification is mathematical
# at this finite fixture, NOT a newly proved ordinary PV Q equivalence.
proof=[
    Rule(A,Z,"premise"), Rule(B,Z,"premise"), Rule(AB,O,"premise"),
    Rule(ZZ,Z,"premise"), # actual ordinary defining equation
    Rule(AB,ZZ,"cong",(0,1)),
    Rule(AB,Z,"trans",(4,3)),
    Rule(Z,AB,"sym",(5,)),
    Rule(Z,O,"trans",(6,2)),
]
root=7

def check(nodes):
    for i,n in enumerate(nodes):
        assert all(0<=k<i for k in n.children)
        ch=[nodes[k] for k in n.children]
        if n.kind=="premise":assert not ch
        elif n.kind=="refl":assert not ch and n.lhs==n.rhs
        elif n.kind=="sym":assert len(ch)==1 and (n.lhs,n.rhs)==(ch[0].rhs,ch[0].lhs)
        elif n.kind=="trans":assert len(ch)==2 and n.lhs==ch[0].lhs and ch[0].rhs==ch[1].lhs and n.rhs==ch[1].rhs
        elif n.kind=="cong":
            assert n.lhs[0]==n.rhs[0] and len(n.lhs)==len(n.rhs)==len(ch)+1
            assert all((k.lhs,k.rhs)==(x,y) for k,x,y in zip(ch,n.lhs[1:],n.rhs[1:]))
        else:raise AssertionError("unknown rule")
check(proof)
def ev(t,env):
    if len(t)==1:return env[t[0]]
    if t[0]=="and":return ev(t[1],env)*ev(t[2],env)
    raise ValueError(t)
def violations(nodes,env):
    return [int(ev(n.lhs,env)!=ev(n.rhs,env)) for n in nodes]
def path(nodes,root,delta):
    assert delta[root];r=[root];checks=0
    while nodes[r[-1]].children:
        cs=nodes[r[-1]].children
        # first k-1 tests, last default
        j=next((j for j,c in enumerate(cs[:-1]) if delta[c]),len(cs)-1)
        checks+=min(j+1,len(cs)-1)
        assert delta[cs[j]]
        r.append(cs[j])
    assert nodes[r[-1]].kind=="premise"
    return r,checks
def reachable(nodes,v,d):
    assert d[v]
    cs=nodes[v].children
    if not cs:return {v}
    return set().union(*(reachable(nodes,c,d) for c in cs if d[c]))
D={};H={}
for i,n in enumerate(proof):
    if not n.children:D[i]=H[i]=0
    else:
        k=len(n.children)
        D[i]=max(D[c]+min(j+1,k-1) for j,c in enumerate(n.children))
        H[i]=1+max(H[c] for c in n.children)

# Exact formal Boolean-polynomial path masks. Idempotent variables
# indexed by ACTUAL proof node comparisons; local selectors are
# disjoint and last defaults, so the sum of all leaf masks is 1.
ONE={frozenset():1}
def plus(*ps):
    q=defaultdict(int)
    for p in ps:
        for k,v in p.items():q[k]+=v
    return {k:v for k,v in q.items() if v}
def times(p,q):
    z=defaultdict(int)
    for a,x in p.items():
        for b,y in q.items():z[a|b]+=x*y
    return {k:v for k,v in z.items() if v}
def var(i):return {frozenset([i]):1}
def notvar(i):return plus(ONE,{frozenset([i]):-1})
def peval(p,d):return sum(v*int(all(d[i] for i in k)) for k,v in p.items())
def local_masks(cs):
    pre=ONE;out=[]
    for i,c in enumerate(cs):
        if i==len(cs)-1:out.append(pre)
        else:out.append(times(pre,var(c)));pre=times(pre,notvar(c))
    assert plus(*out)==ONE
    return out
# Level-layered ABP. Stop at layer H with premise nodes; earlier terminal
# nodes persist. All actual prefix masks calculated without enumerating
# all root-to-leaf paths.
layers=[{root:ONE}]
for _ in range(H[root]):
    nxt={}
    for v,p in layers[-1].items():
        if not proof[v].children:nxt[v]=plus(nxt.get(v,{}),p)
        else:
            for c,m in zip(proof[v].children,local_masks(proof[v].children)):
                nxt[c]=plus(nxt.get(c,{}),times(p,m))
    assert plus(*nxt.values())==ONE
    layers.append(nxt)
assert all(not proof[v].children for v in layers[-1])
assert max(len(k) for p in layers[-1].values() for k in p)<=D[root]

# Give comparison variables independent formal copies at each layer.
# For a leaf mask, its coefficient flattening across a prefix/suffix
# proof cut factors through the at-most-frontier-width intermediate states.
def layer_masks(cs,l):
    pre=ONE;out=[]
    for i,c in enumerate(cs):
        if i==len(cs)-1:out.append(pre)
        else:out.append(times(pre,var((l,c))));pre=times(pre,notvar((l,c)))
    return out
def advance(src,l):
    dst={}
    for v,p in src.items():
        if not proof[v].children:dst[v]=plus(dst.get(v,{}),p)
        else:
            for c,m in zip(proof[v].children,layer_masks(proof[v].children,l)):
                dst[c]=plus(dst.get(c,{}),times(p,m))
    return dst
formal=[{root:ONE}]
for l in range(H[root]):formal.append(advance(formal[-1],l))
def suffix(v,l):
    z={v:ONE}
    for j in range(l,H[root]):z=advance(z,j)
    return z
def rank_mod(A,p):
    if not A:return 0
    a=[[v%p for v in r] for r in A];h=0
    for j in range(len(a[0])):
        k=next((i for i in range(h,len(a)) if a[i][j]),None)
        if k is None:continue
        a[h],a[k]=a[k],a[h]
        a[h]=[v*pow(a[h][j],-1,p)%p for v in a[h]]
        for i in range(h+1,len(a)):
            f=a[i][j];a[i]=[(x-f*y)%p for x,y in zip(a[i],a[h])]
        h+=1
        if h==len(a):break
    return h
flatten_controls=0
for l,front in enumerate(formal):
    for j,P in formal[-1].items():
        # exact ABP factor: sum over genuine proof-cut states.
        assert plus(*(times(Q,suffix(v,l).get(j,{})) for v,Q in front.items()))==P
        left={frozenset(x for x in k if x[0]<l) for k in P}
        right={frozenset(x for x in k if x[0]>=l) for k in P}
        M=[[P.get(a|b,0) for b in right] for a in left]
        for p in (2,3,5,7):
            assert rank_mod(M,p)<=len(front)
            flatten_controls+=1

# Actual source rows, old term truth, all routing alternatives.
R={};paths={};reach={};raw_w={(0,0):2,(0,1):-1,(1,0):-1,(1,1):1}
m=14
# ROOT1479's actual signed weight calibration, represented by diag pairs.
W={(0,0):(0,3**m),(0,1):(4-2**m,9-3**m),(1,0):(1,0),(1,1):(2**m-1,0)}
def add(*xs):return tuple(sum(x[k] for x in xs) for k in range(2))
def mul(k,x):return tuple(k*v for v in x)
X=add(*W.values())
assert X==(4,9)
for a,b,h,qvals,passed in actual:
    key=(int(a),int(b))
    d=violations(proof,{"0":0,"1":1,"a":key[0],"b":key[1]})
    assert d[:3]==[int(not q) for q in qvals]
    assert d[3]==0
    r,checks=path(proof,root,d)
    assert checks<=D[root] and len(r)-1<=H[root]
    R[key]=d;paths[key]=r;reach[key]=reachable(proof,root,d)
    assert r[-1] in reach[key]
    for l,masks in enumerate(layers):
        v=r[min(l,len(r)-1)]
        assert peval(masks[v],d)==1
        assert all(peval(p,d)==int(u==v) for u,p in masks.items())
        assert d[v]
# Actual route ignores redundant raw failures if derived edge is true.
assert reach=={(0,0):{2},(0,1):{2},(1,0):{2},(1,1):{0,1}}

def val(x,p):
    if not x:return float("inf")
    r=0
    while x%p==0:x//=p;r+=1
    return r
def rank(x):return 2*sum(v!=0 for v in x)
def vmin(x,p):return min(val(v,p) for v in x)
cuts=[]
for l,ms in enumerate(layers):
    T={}
    for v,p in ms.items():
        T[v]=add(*(mul(peval(p,R[x]),W[x]) for x in W))
    assert add(*T.values())==X
    cuts.append({"layer":l,"aggregates":[(v,t,rank(t),vmin(t,2),vmin(t,3)) for v,t in T.items()]})
    print(f"cut {l}: {cuts[-1]['aggregates']}")
# Raw first-failure calibration (not proof routing)
raw_a=add(W[1,0],W[1,1])
assert raw_a==(2**m,0)
# Candidate 10 has actual A failure but cannot be routed to that
# premise along any actual violated path through AB=0, which is TRUE.
assert R[1,0][0]==1 and 0 not in reach[1,0]

# All possible integer signed splits at the leaf frontier form an
# affine transfer lattice. Only candidate 11 can vary between0,1:
# generator W11*(e1-e0); leaf2 block is invariant for every split.
base={j:(0,0) for j in range(4)}
for x,r in paths.items():base[r[-1]]=add(base[r[-1]],W[x])
gens=[]
for x,rs in reach.items():
    v=paths[x][-1]
    for u in rs-{v}:gens.append((v,u,W[x]))
assert gens==[(0,1,W[1,1])]
invariant=base[2]
assert invariant==add(W[0,0],W[0,1],W[1,0])==(5-2**m,9)
assert rank(invariant)==rank(X)==4 and vmin(invariant,2)==vmin(invariant,3)==0
# Exact proof-path routing cannot yield strict local type-discard:
# pure invariant block type always retained at any positive precision.
for k in range(-50,51):
    p,q,w=gens[0]
    B=dict(base);B[p]=add(B[p],mul(-k,w));B[q]=add(B[q],mul(k,w))
    assert add(*B.values())==X and B[2]==invariant
print(flatten_controls,"formal ABP cut flattening rank controls")
print("router degree bound",D[root],"depth",H[root],"frontier widths",[len(x) for x in layers])
print("reachable failed literal sets",reach)
print("raw first-failure A block",raw_a,"proof-route invariant AB=1 block",invariant)
print("signed transfer lattice single generator",gens[0],"; 101 split controls")

# Same generic proof rule router tested against exhaustive assignments
# to a family of genuine syntactic congruence proofs with n Boolean leaves.
# A fixed term language binary AND; balanced tree combines n input
# equalities to prove AND-all=0; final premise AND-all=1.
generic_controls=0
for n in range(1,7):
    P=[];inputs=[("v"+str(i),) for i in range(n)]
    for v in inputs:P.append(Rule(v,Z,"premise"))
    def build(ids):
        if len(ids)==1:return ids[0]
        l=build(ids[:len(ids)//2]);r=build(ids[len(ids)//2:])
        f=("and",P[l].lhs,P[r].lhs);g=("and",P[l].rhs,P[r].rhs)
        P.append(Rule(f,g,"cong",(l,r)));c=len(P)-1
        assert g==ZZ
        P.append(Rule(ZZ,Z,"premise"));z=len(P)-1
        P.append(Rule(f,Z,"trans",(c,z)));return len(P)-1
    body=build(list(range(n)));T=P[body].lhs
    P.append(Rule(Z,T,"sym",(body,)));s=len(P)-1
    P.append(Rule(T,O,"premise"));p=len(P)-1
    P.append(Rule(Z,O,"trans",(s,p)));top=len(P)-1
    check(P)
    for vals in product((0,1),repeat=n):
        env={"0":0,"1":1,**dict(zip((v[0] for v in inputs),vals))}
        d=violations(P,env)
        r,_=path(P,top,d)
        assert r[-1] in reachable(P,top,d)
        generic_controls+=1
print(generic_controls,"generic balanced syntactic derivation route controls")
# JSON explicit source matrices and routed candidate truth.
def jval(x):return None if x==float("inf") else x
obj={"proof":[{"lhs":n.lhs,"rhs":n.rhs,"kind":n.kind,"children":n.children} for n in proof],
     "root":root,"degree_bound":D[root],"depth":H[root],
     "source":[{"bits":x,"actual_Q_violations":R[x][:3],"all_proof_violations":R[x],
                "route":paths[x],"reachable_premises":sorted(reach[x]),"signed_weight_diag_pair":W[x]} for x in R],
     "cut_aggregates":[{"layer":c["layer"],"aggregates":[[v,t,r,jval(a),jval(b)] for v,t,r,a,b in c["aggregates"]]} for c in cuts],
     "raw_first_failure_A":raw_a,"proof_routing_transfer_generators":gens,
     "invariant_full_rank_unit_block":invariant}
args.output.write_text(json.dumps(obj,indent=2)+"\n")
