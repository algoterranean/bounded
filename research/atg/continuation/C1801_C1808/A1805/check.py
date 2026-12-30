"""Finite actual signed raw noncausal affine quotient tree; fixture records copy q."""
from pathlib import Path
import importlib.util
import sys
import random
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey

path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1805)
d=3; R=1; fan=2; S=sum(fan**i for i in range(1,d+1))
nk=8*S; block=12; nh=block*d
def parity(x):return x.bit_count()&1
def xor_row(x,y):return tuple(a^b for a,b in zip(x,y))
def eliminate(rows,idx,nb):
    rows=list(rows); piv={}; n=0
    for j in range(nb):
        i=next((i for i in range(n,len(rows)) if rows[i][idx]>>j&1),None)
        if i is None: continue
        rows[n],rows[i]=rows[i],rows[n]
        for i in range(len(rows)):
            if i!=n and rows[i][idx]>>j&1:rows[i]=xor_row(rows[i],rows[n])
        piv[j]=n;n+=1
    return rows,{j:rows[i] for j,i in piv.items()}
def solve(rows,nb):
    # pairs mask,rhs
    rr,piv=eliminate(rows,0,nb)
    if any(m==0 and v for m,v in rr):return None
    return sum(v<<j for j,(m,v) in piv.items())
def basis(masks):
    b={}
    for m in masks:
        x=m
        while x:
            j=x.bit_length()-1
            if j in b:x^=b[j]
            else:b[j]=x;break
    return list(b.values())
def coords(x,bs):
    piv={v.bit_length()-1:(i,v) for i,v in enumerate(bs)}
    c=0
    while x:
        j=x.bit_length()-1
        i,v=piv[j]; x^=v;c^=1<<i
    return c

def project(prefix,obs):
    # prefix triples keymask,padmask,rhs
    hr,hp=eliminate(prefix,1,nh)
    kr,kp=eliminate([(k,v) for k,h,v in hr if not h],0,nk)
    assert not any(k==0 and v for k,v in kr)
    adjusted=[]
    for i,(k,h,c) in enumerate(obs):
        for j,rr in hp.items():
            if h>>j&1:k,h,c=xor_row((k,h,c),rr)
        for j,(krow,v) in kp.items():
            if k>>j&1:k^=krow;c^=v
        adjusted.append((k,h,c,1<<i))
    transformed,ep=eliminate(adjusted,1,nh)
    bs=basis([k for k,h,c,tr in transformed if not h])
    return transformed,bs

def target(transformed,bs,residual):
    # pivot-bearing E rows can be set to zero; residual rows fixed by k
    rhs=[]
    for k,h,c,tr in transformed:
        v=0 if h else c^parity(coords(k,bs)&residual)
        rhs.append((tr,v))
    y=solve(rhs,len(transformed));assert y is not None
    return y

def raw(y,history):
    # literal raw formula records all observation bits in tautology order
    # one unit clause, optionally contradictory, determines actual truth.
    s=sum(sum(r[1]) for r in history)&1
    C=[((0,1),)]
    if ((y.bit_count()+len(history))&1)^s:C.append(((0,0),))
    for j in range(block+1):
        C.append(((0,1),(0,0)) if y>>j&1 else ((0,0),(0,1)))
    f=tuple(a.encode(tuple(C)));assert a.parse(f)==tuple(C)
    return f
def msg(f):return len(f).to_bytes(4,'big')+bytes(f)
def response(q,recipe):
    kind,f,x=recipe
    return ('P',x) if kind=='P' else ('N',q,x,f)
def verify(q,recipe,r):
    kind,f,data=recipe
    if kind=='P':return r==('P',data) and a.verify(f,data)
    _,qq,(i,s),ff=r
    if qq!=q or ff!=f:return False
    try:Ed25519PublicKey.from_public_bytes(q[0][32*i:32*(i+1)]).verify(s,msg(f))
    except Exception:return False
    return True
def make_obs(depth,history):
    # Every round uses disjoint padding block, random dependence on all
    # key slots; mix output rows so residual direction is not syntactically last.
    rows=[(rng.getrandbits(nk),1<<(depth*block+j),rng.randrange(2)) for j in range(block)]
    rows.append((rng.getrandbits(nk),0,rng.randrange(2)))
    for _ in range(6*(block+1)):
        i,j=rng.sample(range(block+1),2);rows[i]=xor_row(rows[i],rows[j])
    # composed prior-record q field contributes an extra key mask
    if history and history[-1][0]=='N':
        k,h,c=rows[0];rows[0]=(k^1,h,c)
    return rows

nodes=checks=changed=zero=one=neg=pos=0
for run in range(20):
    keys=[None]*S; nextslot=[0]; tree={}
    def build(path,prefix,history):
        global nodes,zero,one,pos,neg
        if len(path)==d:return
        obs=make_obs(len(path),history)
        tr,bs=project(prefix,obs)
        assert len(bs)<=R
        if len(bs):one+=1
        else:zero+=1
        tree[path]=(obs,bs,{})
        for res in range(1<<len(bs)):
            y=target(tr,bs,res)
            f=raw(y,history)
            idx=nextslot[0];nextslot[0]+=1
            sk=Ed25519PrivateKey.generate();keys[idx]=sk.public_key().public_bytes_raw()
            w=a.mark((1,))
            if a.verify(f,w):recipe=('P',f,w);pos+=1
            else:
                assert not a.verify(f,a.mark((0,)))
                recipe=('N',f,(idx,sk.sign(msg(f))));neg+=1
            ext=prefix+[(k,h,((y>>j)&1)^c) for j,(k,h,c) in enumerate(obs)]
            tree[path][2][res]=(y,recipe,ext);nodes+=1
            build(path+(res,),ext,history+[recipe])
    build((),[],[])
    # If residual rank drops to zero, unused fixed-layout slots still filled.
    for i in range(S):
        if keys[i] is None:keys[i]=Ed25519PrivateKey.generate().public_key().public_bytes_raw()
    # observation sees first byte of every actual final public key slot
    kval=sum(keys[i][0]<<(8*i) for i in range(S))
    path=();history=[];planned=[];prefix=[]
    for depth in range(d):
        obs,bs,children=tree[path]
        res=sum(parity(x&kval)<<i for i,x in enumerate(bs))
        y,recipe,prefix=children[res]
        planned.append((obs,y,recipe));history.append(recipe);path+=(res,)
    hval=solve([(h,b^parity(k&kval)) for k,h,b in prefix],nh);assert hval is not None
    q=(b''.join(keys),hval.to_bytes((nh+7)//8,'little'))
    history=[];records=[]
    for depth,(obs,y,recipe) in enumerate(planned):
        # If previous response was negative, check actual whole q copy and its
        # contribution, rather than relying on a provisional record.
        assert not records or records[-1][0]!='N' or records[-1][1]==q
        actual=0
        for i,(k,h,c) in enumerate(obs):
            # Reconstruct uncomposed source's row: its separate earlier-record
            # full-q read equals one bit of that actual final list.
            if i==0 and history and history[-1][0]=='N':
                q_from_record=records[-1][1]
                bit=q_from_record[0][0]&1
                value=parity((k^1)&kval)^parity(h&hval)^c^bit
            else:
                value=parity(k&kval)^parity(h&hval)^c
            actual|=value<<i
        if depth==0:
            ref=sum(c<<i for i,(k,h,c) in enumerate(obs))
            changed+=actual!=ref
        assert actual==y and raw(actual,history)==recipe[1]
        r=response(q,recipe);assert verify(q,recipe,r)
        history.append(recipe);records.append(r);checks+=1

# exhaustive small correction group control
finite=0
for A in range(16):
  for B in range(16):
    imA={sum(parity(((A>>(2*i))&3)&k)<<i for i in range(2)) for k in range(4)}
    imB={sum(parity(((B>>(2*i))&3)&h)<<i for i in range(2)) for h in range(4)}
    if imA<=imB:
      for z in imA:
        assert z in imB;finite+=1
print(f'{nodes} virtual nodes ({pos} SAT, {neg} signed UNSAT); {checks} exact q-record replies; {changed} noncausal changed first targets; {one} rank-one/{zero} rank-zero residual nodes; {finite} finite image corrections')
