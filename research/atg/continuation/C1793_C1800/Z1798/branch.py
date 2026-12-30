"""Finite real Ed25519 authority-list, actual raw query and full-q record recipe controls."""
from pathlib import Path
import importlib.util,sys,random,hashlib
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey, Ed25519PublicKey
path=Path(__file__).resolve().parents[2]/'C1505_C1512'/'A1510'/'closure2sat.py'
sp=importlib.util.spec_from_file_location('closure2sat',path)
a=importlib.util.module_from_spec(sp);sys.modules[sp.name]=a;sp.loader.exec_module(a)
rng=random.Random(1798)
R=3;fan=1<<R;depth=3
slots=sum(fan**i for i in range(1,depth+1))
def frame(f):return bytes(f)
def msg(f):return len(f).to_bytes(4,'big')+frame(f)
def raw_query(y,history):
    # prior static datum and observations both influence exact literal raw key
    state=sum(sum(h[1]) for h in history)&7
    C=[((0,1),)] if (y^state)&1 else [((0,1),),((0,0),)]
    C += [((0,1),(0,0))]*((y+state)%5)
    f=tuple(a.encode(tuple(C)));assert a.parse(f)==tuple(C)
    return f
def projections(q,history,records,masks):
    # includes global final q and prior record's full q copy (same final bytes)
    v=int.from_bytes(q,'little')
    y=sum(((v&masks[i]).bit_count()&1)<<i for i in range(R))
    if history and records[-1][0]=='N':
        trace_q=records[-1][1]
        y ^= ((int.from_bytes(trace_q,'little')&masks[0]).bit_count()&1)<<2
    return y

def build_response(q,recipe):
    kind,f,data=recipe
    if kind=='P':return ('P',data)
    i,s=data
    # explicit fixture record retains full final q, never precomputed in branch
    return ('N',q,i,s,f)
def good(q,recipe,response):
    kind,f,data=recipe
    if kind=='P':return response==('P',data) and a.verify(f,data)
    _,qq,i,s,ff=response
    if qq!=q or ff!=f or (i,s)!=data:return False
    try:Ed25519PublicKey.from_public_bytes(q[32*i:32*(i+1)]).verify(s,msg(f))
    except Exception:return False
    return True
nodes=replychecks=changed=neg=pos=0
for run in range(24):
    keys=[None]*slots;tree={};nextslot=0
    masks=[rng.getrandbits(32*8*slots) for _ in range(R)]
    def branch(path,history):
        global_dummy=None
        nonlocal_stub=None
        global nextslot,nodes,neg,pos
        if len(path)==depth:return
        for y in range(fan):
            f=raw_query(y,history)
            i=nextslot;nextslot+=1
            sk=Ed25519PrivateKey.generate();keys[i]=sk.public_key().public_bytes_raw()
            w=a.mark((1,))
            if a.verify(f,w):
                recipe=('P',f,w);pos+=1
            else:
                assert not a.verify(f,a.mark((0,)))
                recipe=('N',f,(i,sk.sign(msg(f))));neg+=1
            tree[path+(y,)]=recipe;nodes+=1
            branch(path+(y,),history+[recipe])
    branch((),[])
    assert nextslot==slots
    q=b''.join(keys);assert len(q)==32*slots
    path=();history=[];records=[]
    for i in range(depth):
        y=projections(q,history,records,masks)
        dummyq=bytes(len(q))
        # dummy observation is simply a test of final-list sensitivity for first round
        if i==0 and y!=projections(dummyq,[],[],masks):changed+=1
        recipe=tree[path+(y,)]
        assert raw_query(y,history)==recipe[1]
        response=build_response(q,recipe)
        assert good(q,recipe,response)
        history.append(recipe);records.append(response);path+=(y,);replychecks+=1
print(f'{nodes} virtual nodes ({pos} raw SAT, {neg} signed UNSAT), {replychecks} actual final-list replies, {changed} noncausal first-query changes')
