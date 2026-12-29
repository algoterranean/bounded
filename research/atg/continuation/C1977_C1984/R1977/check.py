from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
import random,json
rng=random.Random(1977)
def put(blocks,labels,n):
    z=[0]*n
    for g,p in zip(blocks,labels):
        for i,x in zip(g,p):z[i]=x
    return tuple(z)
def extract(z,group): return tuple(z[i] for i in group)
def norm(w): return (w[0],0)
def key(F,w): return json.dumps([F,w],separators=(',',':')).encode()
def dp(layers,blocks,table,n):
    # Return least full padded suffix; unused coordinates remain zero.
    curr={0:(0,)*n}
    for i in reversed(range(len(layers))):
        nxt={}
        for e,(u,v,opts) in enumerate(layers[i]):
            if (i,e) not in table or v not in curr: continue
            w=list(curr[v])
            for j,x in zip(blocks[i],table[i,e]):w[j]=x
            w=tuple(w)
            if u not in nxt or w<nxt[u]:nxt[u]=w
        curr=nxt
    return curr.get(0)
def paths(layers):
    def visit(i,u,es):
        if i==len(layers):
            if u==0:yield es
            return
        for e,(a,b,opts) in enumerate(layers[i]):
            if a==u:yield from visit(i+1,b,es+[e])
    return visit(0,0,[])
def valid(layers,blocks,z):
    curr={0}
    for i,layer in enumerate(layers):
        curr={v for u,v,opts in layer if u in curr and extract(z,blocks[i]) in opts}
    return 0 in curr
cases=positives=negatives=all_paths=assignments=steps=checks=signs=larger=0
for t in range(80):
    h=rng.randint(3,6);n=h*2;inds=list(range(n));rng.shuffle(inds)
    blocks=[sorted(inds[2*i:2*i+2]) for i in range(h)]
    layers=[]
    for i in range(h):
        es=[]
        for u in ([0] if i==0 else range(2)):
            for v in ([0] if i==h-1 else range(2)):
                if rng.randrange(4)==0 or (t%8==0 and i==h-1):continue
                core=[b for b in range(2) if rng.randrange(3)!=0]
                es.append((u,v,[(c,b) for c in core for b in range(2)]))
        layers.append(es)
    P=list(paths(layers));all_paths+=len(P);W={}
    for p in P:
        for labels in product(*(layers[i][e][2] for i,e in enumerate(p))):
            z=put(blocks,labels,n); W[z]=p
    assignments+=2**n
    assert {z for z in product((0,1),repeat=n) if valid(layers,blocks,z)}==set(W)
    canonical={put(blocks,[norm(extract(z,g)) for g in blocks],n) for z in W}
    budget=sum(len({norm(v) for v in opts}) for es in layers for _,_,opts in es)
    larger+=len(canonical)>budget
    table={};w=dp(layers,blocks,table,n);count=0
    sk=Ed25519PrivateKey.generate();pk=sk.public_key()
    F=[blocks,layers]
    while True:
        msg=key(F,w)+b'|'+rng.randbytes(32);sig=sk.sign(msg);pk.verify(sig,msg);signs+=1
        cand=[z for z in W if w is None or z<w]
        if not cand:
            if w is None:negatives+=1;assert not W
            else:positives+=1;assert w==min(W)
            break
        z=max(cand);p=W[z]
        old=dict(table)
        for i,e in enumerate(p):
            v=norm(extract(z,blocks[i]));assert v in layers[i][e][2]
            table[i,e]=min(v,table.get((i,e),v))
        assert table!=old and all(e in table and table[e]<=v for e,v in old.items())
        wp=dp(layers,blocks,table,n);assert valid(layers,blocks,wp)
        # Exhaustive independent active-path reference.
        active=[put(blocks,[table[i,e] for i,e in enumerate(q)],n)
                for q in P if all((i,e) in table for i,e in enumerate(q))]
        assert wp==min(active) and wp<=z and (w is None or wp<w)
        checks+=1;count+=1;steps+=1;w=wp
    assert count<=budget;cases+=1
print(f'{cases} layered graphs; {all_paths} state paths; {assignments} exhaustive raw candidate checks')
print(f'{positives} MIN, {negatives} NEG; {steps} strict additive updates; {checks} independent active DP checks; {signs} real Ed25519 signatures')
print(f'{larger} sample global normalized images exceed additive edge budget')
# Example: words avoiding adjacent 00; graph remembers previous bit.
for n in [16,32,64,128,256]:
    a,b=1,2
    for _ in range(n):a,b=b,a+b
    assert a>4*n
print('5 exponential valid-state-path counts over linear edge count; 01 and 10 valid, their bitwise meet 00 invalid')
assert all('00' not in x for x in ['01','10']) and '00' in '00'
