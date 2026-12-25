"""G279 finite factor checks only; no claim about native producer geometry."""
from itertools import product
import random

def tuples(bag, dom):
    return product(*(dom[v] for v in bag))

def activate(a, mask):
    return all(a[f] in S for f, S in mask.items())

def solve(dom, bags, parents, owners, certs):
    # tuples use same order as bag, with a rooted parent-before-child tree
    local = [[] for _ in bags]
    for i, mask in certs:
        bi = next(b for b, bag in enumerate(bags)
                  if set(mask) | {i} <= set(bag))
        local[bi].append((i,mask))
    tab = [None]*len(bags)
    forbidden = set()
    for b in reversed(range(len(bags))):
        bag = bags[b]
        tab[b] = {}
        for t in tuples(bag, dom):
            a = dict(zip(bag,t))
            if any(not a[i] and activate(a,mask) for i,mask in local[b]):
                forbidden.add((b,t))
                continue
            own = sum(a[i] for i, ob in owners.items() if ob == b)
            for c,p in enumerate(parents):
                if p != b: continue
                overlap = set(bag) & set(bags[c])
                good = [cost for u,cost in tab[c].items()
                        if all(a[v] == u[bags[c].index(v)] for v in overlap)]
                if not good: break
                own += min(good)
            else:
                tab[b][t] = own
    def extract(b,t):
        a = dict(zip(bags[b],t))
        for c,p in enumerate(parents):
            if p != b: continue
            overlap = set(bags[b]) & set(bags[c])
            u = min((u for u in tab[c] if all(a[v] == u[bags[c].index(v)]
                      for v in overlap)), key=tab[c].get)
            a.update(extract(c,u))
        return a
    root = min(tab[0], key=tab[0].get)
    return tab[0][root], extract(0,root), forbidden

def brute(dom, certs):
    fields = [v for v in dom if v.startswith("f")]
    return min(len({i for i,m in certs if activate(dict(zip(fields,T)),m)})
               for T in tuples(fields,dom))

def main():
    rnd = random.Random(279)
    # y0 spans both local regions, y1 and y2 occur only once; their costs
    # can never be charged more than once by the global minimization.
    bags=[("f1","y0","y1"),("f1","f2","y0"),("f2","f3","y0","y2")]
    parent=[-1,0,1]
    owners={"y0":0,"y1":0,"y2":2}
    dom={v: (0,1) if v.startswith("y") else (0,1,2)
         for bag in bags for v in bag}
    certs=[]
    old_forbid=set()
    for step in range(60):
        val,a,forbid=solve(dom,bags,parent,owners,certs)
        assert val==brute(dom,certs)
        assert old_forbid <= forbid
        old_forbid=forbid
        if val==3: break
        # Generate a valid abstract matching batch on every currently selected
        # field assignment. Vary support and mask sizes within the given bag.
        for i in owners:
            bag=rnd.choice([bag for bag in bags if i in bag])
            fields=[v for v in bag if v.startswith("f")]
            fields=rnd.sample(fields,rnd.randint(1,len(fields)))
            mask={v: {a[v]} | ({rnd.choice(dom[v])} if rnd.random()<.3 else set())
                  for v in fields}
            certs.append((i,mask))
        val2,_,forbid2=solve(dom,bags,parent,owners,certs)
        assert forbid < forbid2
        assert val2==brute(dom,certs)
    assert solve(dom,bags,parent,owners,certs)[0]==3
    # Unary-mask shared-label factorization has MaxCut objective.
    for n in range(2,8):
        E=[(u,v) for u in range(n) for v in range(u+1,n) if rnd.randrange(2)]
        if not E: continue
        d={f"f{v}":(0,1) for v in range(n)}
        cs=[]
        for e,(u,v) in enumerate(E):
            cs.extend([(f"y{e}a",{f"f{u}":{1}}),(f"y{e}a",{f"f{v}":{0}}),
                       (f"y{e}b",{f"f{u}":{0}}),(f"y{e}b",{f"f{v}":{1}})])
        cut=max(sum(x[u]!=x[v] for u,v in E) for x in product((0,1),repeat=n))
        assert brute(d,cs)==2*len(E)-cut
    # Fixed-control output mapping: each variable occurs at an emission position
    # that is either a constant bit or a shared original binary field.
    for trial in range(60):
        mapping=[rnd.choice((0,1,"f0","f1","f2")) for _ in range(5)]
        clauses=[[(rnd.randrange(5),rnd.randrange(2)) for _ in range(rnd.randrange(1,4))]
                 for _ in range(6)]
        masks=[]
        for clause in clauses:
            mask={}
            for j, required_true in clause:
                field=mapping[j]
                required_false=1-required_true
                if isinstance(field,int):
                    if field!=required_false: break
                else:
                    mask.setdefault(field,{0,1}).intersection_update({required_false})
                    if not mask[field]: break
            else:
                masks.append(mask)
        for values in product((0,1),repeat=3):
            a=dict(zip(("f0","f1","f2"),values))
            out=[v if isinstance(v,int) else a[v] for v in mapping]
            failure=any(all(out[j]!=b for j,b in cl) for cl in clauses)
            assert failure==any(activate(a,m) for m in masks)
    print("G279 checks passed: exact min-sum, distinct class OR, strict tuple progress, unary MaxCut, fixed-control clause compilation")
if __name__=="__main__":
    main()
