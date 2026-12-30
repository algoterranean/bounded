import itertools,random
rng=random.Random(2113)
def var(i):return ('var',i)
def app(c,*ts):return ('app',c,ts)
def prim(name,n):return (name,n)
Z=app(prim('zero',0))
def comp(n,t):return ('compose',n,t)
def note(n,g,h0,h1,b):return ('notation',n+1,g,h0,h1,b)
def ev(c,x):
    p=c[0]
    if p=='zero':return 0
    if p=='succ':return x[0]+1
    if p=='add':return x[0]+x[1]
    if p=='mul':return x[0]*x[1]
    if p=='len':return x[0].bit_length()
    if p=='msp':return x[0]>>min(x[1],x[0].bit_length()+1)
    if p=='smash':
        k=x[0].bit_length()*x[1].bit_length()
        if k>1000:raise OverflowError
        return 1<<k
    if p=='compose':return et(c[2],x)
    if p=='notation':
        g,h0,h1,b=c[2:]
        y=x[0];tail=x[1:]
        def go(y):
            if y>10000:raise OverflowError
            v=ev(g,tail) if y==0 else ev(h1 if y%2 else h0,[go(y//2),y//2]+tail)
            return v if v<=ev(b,[y]+tail) else 0
        return go(y)
    raise AssertionError(p)
def et(t,x):return x[t[1]] if t[0]=='var' else ev(t[1],[et(a,x) for a in t[2]])
def zc(c):
    return c[0]=='zero' or (c[0]=='compose' and zt(c[2])) or (c[0]=='notation' and zc(c[5]))
def zt(t):
    if t[0]=='var':return False
    c,ts=t[1:]
    if zc(c):return True
    if c[0]=='add':return zt(ts[0]) and zt(ts[1])
    if c[0]=='mul':return zt(ts[0]) or zt(ts[1])
    if c[0] in ('len','msp'):return zt(ts[0])
    return False
def dc(c):
    if zc(c):return set()
    if c[0]=='compose':return dt(c[2])
    if c[0]=='notation':
        g,h0,h1,b=c[2:]
        return {0}|{j+1 for j in dc(g)}|{j-1 for j in dc(h0)|dc(h1) if j>=2}|{j for j in dc(b) if j>=1}
    return set(range(c[1]))
def dt(t):
    if zt(t):return set()
    if t[0]=='var':return {t[1]}
    c,ts=t[1:]
    return set().union(*(dt(ts[j]) for j in dc(c)))
def sub(t,a):
    return a[t[1]] if t[0]=='var' else app(t[1],*(sub(q,a) for q in t[2]))
def ex(t,k):
    if k==0 or t[0]=='var':return t
    c,ts=t[1:];a=[ex(q,k-1) for q in ts]
    if c[0]=='compose':return ex(sub(c[2],a),k-1)
    if c[0]=='notation' and zt(ex(app(c[5],*a),k-1)):return Z
    return app(c,*a)
def gen(n,k):
    if k==0 or rng.randrange(4)==0:return var(rng.randrange(n)) if n and rng.randrange(2) else Z
    if rng.randrange(4)==0:
        m=rng.randrange(1,4);c=comp(m,gen(m,k-1));return app(c,*(gen(n,k-1) for _ in range(m)))
    if rng.randrange(6)==0:
        m=1;g=comp(m,gen(m,k-1));h0=comp(m+2,gen(m+2,k-1));h1=comp(m+2,gen(m+2,k-1));b=comp(m+1,gen(m+1,k-1))
        return app(note(m,g,h0,h1,b),gen(n,k-1),gen(n,k-1))
    name,arity=rng.choice([('succ',1),('add',2),('mul',2),('len',1),('msp',2),('smash',2)])
    return app(prim(name,arity),*(gen(n,k-1) for _ in range(arity)))
terms=[gen(3,3) for _ in range(350)]
red=vals=zero=improved=skipped=0
for t in terms:
    u=ex(t,3);d=dt(u);improved+=len(d)<len(dt(t))
    for x in itertools.product(range(3),repeat=3):
        try:
            a=et(t,list(x));b=et(u,list(x));c=et(u,[v if j in d else 0 for j,v in enumerate(x)])
        except OverflowError:
            skipped+=1;continue
        assert a==b==c
        if zt(t) or zt(u):assert a==0;zero+=1
        vals+=1;red+=len(d)<3
# concrete caller zero and cap-zero cases
mul=app(comp(2,app(prim('mul',2),var(0),var(1))),var(0),Z)
cap=app(note(1,comp(1,var(0)),comp(3,var(1)),comp(3,var(0)),comp(2,var(1))),var(0),Z)
for t in [mul,cap]:
    assert dt(t)=={0} and dt(ex(t,2))==set()
    for v in range(32):assert et(t,[v])==et(ex(t,2),[v])==0
# Literal archived pair/list codec, exact redaction despite changed offsets.
def pair(a,b):return (1,)*len(a)+(0,)+a+b+(1,)
def encode(ws):
    z=(1,)
    for w in reversed(ws):z=pair(w,z)
    return z
def readpair(z):
    assert z and z[-1]==1
    n=z.index(0);raw=z[n+1:-1];assert len(raw)>=n
    return raw[:n],raw[n:]
def decode(z):
    ws=[]
    while z!=(1,):
        t,z=readpair(z);ws.append(t)
    return ws
packed=slots=0
for _ in range(1000):
    ws=[tuple(rng.randrange(2) for _ in range(rng.randrange(0,30))) for j in range(rng.randrange(1,9))]
    keep=[rng.randrange(2) for w in ws]
    z=encode(ws);redacted=[w if keep[j] else () for j,w in enumerate(ws)]
    zz=encode(redacted)
    assert decode(z)==ws and decode(zz)==redacted and len(decode(zz))==len(ws)
    for j,w in enumerate(ws):
        if keep[j]:assert decode(z)[j]==decode(zz)[j];slots+=1
    packed+=1
print('actual archived-constructor term controls',len(terms),'evaluations',vals,'proper redactions',red,'zero cases',zero,'support improvements',improved,'oversize skipped',skipped)
print('caller-zero and caller-cap-zero concrete evaluations',64)
print('actual archived tuple-codec fixtures',packed,'preserved public slots',slots)
