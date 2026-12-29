from pathlib import Path
from itertools import product
from collections import Counter
import random,sys
C=Path(__file__).resolve().parents[2]
base=C/'C2249_C2256/R2249/check.py';env={'__file__':str(base)}
exec(base.read_text().split('rng=random.Random(2249)')[0],env)
zero,add,neg,span,dim=(env[k] for k in ('zero','add','neg','span','dim'))
nodes=('', 'L','R','LL','LR','RL','RR')
leaves=nodes[3:]
def contract(bags,sp,local,p,m,mod):
    # local[(leaf, tuple mode values)] counts PRIVATE local records.
    # Edge alphabet is point overlap and exact common bag assignment.
    bound=[]
    def go(v,parent):
        inside=[u for u in leaves if u.startswith(v)]
        U=span([x for u in inside for x in sp[u]],p,m)
        V=span([x for u in leaves if u not in inside for x in sp[u]],p,m)
        H=U&V
        sep=tuple(sorted(set(bags[v])&set(bags[parent]))) if parent is not None else ()
        bound.append(len(H)*2**len(sep));out=Counter()
        ch=[v+'L',v+'R'] if v not in leaves else []
        childtables=[go(w,v) for w in ch]
        for z in product((0,1),repeat=len(bags[v])):
            state=dict(zip(bags[v],z));key=tuple(state[i] for i in sep)
            if not ch:
                for y,c in local[(v,z)].items():
                    if y in H:out[y,key]=(out[y,key]+c)%mod
                continue
            vals=[]
            for w,tab in zip(ch,childtables):
                ss=tuple(sorted(set(bags[w])&set(bags[v])))
                k=tuple(state[i] for i in ss)
                vals.append([(y,c) for (y,z),c in tab.items() if z==k])
            for (a,x),(b,y) in product(*vals):
                s=add(a,b,p)
                if s in H:out[s,key]=(out[s,key]+x*y)%mod
        return out
    return go('',None).get((zero(m),()),0),max(bound)
def check_running(bags):
    modes=set(sum((list(b) for b in bags.values()),[]))
    for v in modes:
        seen={u for u in nodes if v in bags[u]}
        todo=[min(seen,key=len)];reach=set(todo)
        while todo:
            x=todo.pop()
            for y in seen-reach:
                if len(x)==len(y)+1 and x.startswith(y) or len(y)==len(x)+1 and y.startswith(x):
                    reach.add(y);todo.append(y)
        assert reach==seen
    return sorted(modes)
def direct(bags,local,p,m):
    total=0;modes=check_running(bags)
    for z in product((0,1),repeat=len(modes)):
        state=dict(zip(modes,z));lists=[local[u,tuple(state[i] for i in bags[u])] for u in leaves]
        for ys in product(*[tuple(D) for D in lists]):
            s=zero(m);n=1
            for D,y in zip(lists,ys):s=add(s,y,p);n*=D[y]
            if s==zero(m):total+=n
    return total
rng=random.Random(2265);tests=0;cancel=0
bags={u:tuple(i for i in range(3) if (i==0 or (i==1 and u.startswith('L')) or (i==2 and u in ('','L','R','LL','RL')))) for u in nodes}
assert check_running(bags)==[0,1,2]
for p,q in ((2,3),(3,2)):
    for k in range(90):
        m=2
        sp={u:[tuple(rng.randrange(p) for _ in range(m)) for _ in range(rng.randrange(1,3))] for u in leaves}
        D={}
        for u in leaves:
            S=sorted(span(sp[u],p,m))
            for z in product((0,1),repeat=len(bags[u])):
                # Arbitrary nonlinear local record legality/output, not an affine fiber.
                vals=[rng.choice(S) for w in product((0,1),repeat=3) if rng.randrange(3)]
                D[u,z]=Counter(vals)
        count=direct(bags,D,p,m)
        B=3+4*3;M=q**(B+1);assert count<=2**B<M
        cancel+=bool(count and count%q==0)
        for mod in (p,q,q*q,M):
            c,bound=contract(bags,sp,D,p,m,mod)
            assert c==count%mod
            if mod==M:assert (c!=0)==bool(count)
            tests+=1
print('nonlinear local-mode tree controls',tests,'fixed-opposite cancellation cases',cancel)
# Actual historical varying raw rows: affine exposed constraints and
# unconstrained nonlinear private OR blocks, and a real shared selector.
sys.path.insert(0,str(C/'C2241_C2248/D2242'))
from trellis import Q,repair,dotcols
N=Q.N;P=Q.P
def raw(cs):return bytes(Q.mark(N.encode_formula(tuple(cs))))
def pair(x,y,b):return [((x,0),(y,1-b)),((x,1),(y,b))]
E=N.serialize([N.Row(1,(0,0,0,0,0,1,1,1,1,1,1))]*972,1,5)
ep=N.parse(E,5);clock=Q.mark((1,))
def packet(F,u):
    M=N.Machine(Q.unmark(F),5,1,lambda t,a,w:ep[1][N.scan_index(t,a,w)])
    hist=[P.snap(M)];M.step();hist.append(P.snap(M))
    z=bytes(Q.packet(P.build(E,Q.unmark(F),hist,1,u)))
    assert Q.qcheck(E,clock,F,b'',z,ep)
    return z
rows=0;rawchecks=0;packets=0;bitcheck=0;changed=0;net=0
for j,b in ((1,2),(2,3),(3,3)):
    m=2*(j+b);L=tuple((1<<(i//2)) if i<2*j else 0 for i in range(m))
    for r in range(1<<j):
        clauses=sum((pair(2*i,2*i+1,(r>>i)&1) for i in range(j)),[])
        clauses += [((2*i,1),(2*i+1,1)) for i in range(j,j+b)]
        F=raw(clauses);ws=[u for u in product((0,1),repeat=m) if Q.val(F,Q.mark(u))]
        assert len(ws)==2**j*3**b
        rows+=1
        for c in range(1<<j):
            count=sum(dotcols(L,u)==c for u in ws)
            assert count==(2**j*3**b if r==c else 0)
            assert count%3**b==0 and (count%3**(m+1)!=0)==(r==c)
            status,w,metrics=repair(F,L,c,j,8)
            assert (status=='yes')==(r==c)
            rawchecks+=1
            if r==c:
                assert Q.val(F,w) and dotcols(L,Q.unmark(w))==c
                if r==0:
                    z=packet(F,ws[-1]);z2=packet(F,Q.unmark(w))
                    assert Q.fields(z)[:-1]==Q.fields(z2)[:-1]
                    packets+=2;changed+=int(z!=z2);bitcheck+=len(z)+len(z2)
        # explicit source state convolution, actual block counts, no affine fiction
        sp={u:[] for u in leaves};D={}
        for i in range(j):
            v=tuple(int(t==i) for t in range(j));sp[leaves[i%2]].append(v);sp[leaves[2+i%2]].append(v)
        bb={u:() for u in nodes}
        for c in range(1<<j):
            for i,u in enumerate(leaves):
                ys=tuple(((r if i<2 else c)>>t)&1 if t%2==i%2 else 0 for t in range(j))
                n=2**sum(t%2==i for t in range(j))*3**(b if i==0 else 0) if i<2 else 1
                D[u,()]=Counter({ys:n})
            z,bound=contract(bb,sp,D,2,j,3**(m+1))
            assert z==(2**j*3**b if r==c else 0);net+=1
print('actual nonlinear OR row syndrome',rows,'cross repairs',rawchecks,'tree counts',net,'full Q',packets,'changed',changed,'bits',bitcheck)
# Shared mode z lies in all bags of row half; two local clauses each
# (not z or x or y). Connected mode join count 4²+3²=25, not 7².
F=raw([((0,0),(1,1),(2,1)),((0,0),(3,1),(4,1))])
W=[u for u in product((0,1),repeat=5) if Q.val(F,Q.mark(u))]
assert len(W)==25 and [sum(u[0]==z for u in W) for z in (0,1)]==[16,9]
bb={u:((0,) if u.startswith('L') else ()) for u in nodes}
assert check_running(bb)==[0]
sp={u:[] for u in leaves};D={}
for u in leaves:
    if u.startswith('L'):
        for z in (0,1):D[u,(z,)]=Counter({(0,):4-z})
    else:D[u,()]=Counter({(0,):1})
assert contract(bb,sp,D,2,1,5**2)[0]==0
assert contract(bb,sp,D,2,1,5**3)[0]==25
assert contract(bb,sp,D,2,1,5**3)[0]!=49
st,w,_=repair(F,(0,)*5,0,0,8);assert st=='yes' and Q.val(F,w)
z=packet(F,Q.unmark(w));assert z
print('actual shared mode matching count',25,'independent modes would give',49,'mod25 cancellation',True,'full Q',1)
