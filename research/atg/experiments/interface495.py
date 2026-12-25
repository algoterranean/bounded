"""G495 exact weak-interface rank controls on finite genuine PV-term fragments."""
import itertools
def partitions(n):
    def go(p):
        if len(p)==n:yield tuple(p);return
        for i in range(max(p,default=-1)+2):yield from go(p+[i])
    yield from go([])
def rank(rows):
    b={}
    for x in rows:
        while x:
            k=x.bit_length()-1
            if k not in b:b[k]=x;break
            x^=b[k]
    return len(b)
def matrixrank(M):return rank(sum(int(v)<<j for j,v in enumerate(row)) for row in M)

# Ordinary genuine finite PV-term shapes: binary numeral constructors s0/s1,
# max(c_i,0) identities, distinct numeral values; length results unconstrained
# until the actual numerical length identities are deliberately included.
def shared(r):
    terms=['0'];names={'0':0};apps=[]
    for i in range(1,r+1):
        fn='s1' if i%2 else 's0';p=i//2
        term=f'{fn}({terms[p]})';terms.append(term);names[term]=i
        apps.append((fn,(p,),i))
    ds=['0']
    for i in range(1,r+1):
        d=f'max({terms[i]},0)';ds.append(d);names[d]=i;apps.append(('max',(i,0),i))
    assert all(names[ds[i]]==names[terms[i]]==i for i in range(1,r+1))
    assert len({names[x] for x in terms})==r+1
    return names,apps,terms,ds
def local(r,side,returns,bits=(),length_values=False):
    names,apps,terms,ds=shared(r);arg=terms if side==0 else ds
    for i,v in enumerate(returns,1):
        n=f'len({arg[i]})';names[n]=v;apps.append(('len',(i,),v))
    for i,v in enumerate(bits,1):
        assert v in (0,1)
        n=f'iszero({arg[i]})';names[n]=v;apps.append(('iszero',(i,),v))
    if length_values:
        assert all(names[f'len({arg[i]})']==i.bit_length() for i in range(1,r+1))
    # all actual recorded local application congruence (not only length keys)
    table={}
    for f,aa,y in apps:
        key=f,aa
        assert key not in table or table[key]==y
        table[key]=y
    return names,apps,[]

def glue(left,right):
    locals0=(left,right);members=[];terms={};apps=[];rels=[];N=0
    for names,ap,rr in locals0:
        # canonicalize any sparse IDs, preserving all recorded term classes
        vals=sorted(set(names.values()));m={v:N+j for j,v in enumerate(vals)}
        members.append(set(m.values()))
        for t,v in names.items():terms.setdefault(t,[]).append(m[v])
        for f,aa,y in ap:apps.append((f,tuple(m[v] for v in aa),m[y]))
        for f,aa,b in rr:rels.append((f,tuple(m[v] for v in aa),b))
        N+=len(vals)
    p=list(range(N))
    def merge(a,b):
        a,b=p[a],p[b]
        if a==b:return False
        for i,v in enumerate(p):
            if v==b:p[i]=a
        return True
    def collapsed():
        return any(len({p[i] for i in ms})!=len(ms) for ms in members)
    for xs in terms.values():
        for j in xs[1:]:merge(xs[0],j)
    if collapsed():return False
    while True:
        changed=False;seen={}
        for f,aa,y in apps:
            key=(f,tuple(p[v] for v in aa))
            if key in seen:changed=merge(y,seen[key]) or changed
            else:seen[key]=y
        if collapsed():return False
        if not changed:break
    seen={}
    for f,aa,b in rels:
        key=(f,tuple(p[v] for v in aa))
        if key in seen and seen[key]!=b:return False
        seen[key]=b
    return True

r=4;parts=list(partitions(r));assert len(parts)==15
L=[local(r,0,[r+1+j for j in p]) for p in parts]
R=[local(r,1,[r+1+j for j in p]) for p in parts]
M=[[glue(l,rr) for rr in R] for l in L]
assert all(M[i][j]==(i==j) for i in range(len(parts)) for j in range(len(parts)))
assert matrixrank(M)==15
# Add genuine ground numerical bitlength identities: private freedom collapses.
fixed=[i.bit_length() for i in range(1,r+1)]
L0=local(r,0,fixed,length_values=True);R0=local(r,1,fixed,length_values=True)
assert glue(L0,R0) and matrixrank([[glue(L0,R0)]])==1
assert all(all(v>=r+1 for v in [r+1+j for j in p]) for p in parts) # none meet these new shared value equations

# Shared-label and private partition signatures, plus actual Boolean-result slots
# with only their true Boolean range equations imposed in this finite fragment.
r=2;b=r+1;sig=[]
for privmask in range(1<<r):
    private=[i for i in range(r) if privmask>>i&1]
    shared_indices=[i for i in range(r) if i not in private]
    for ps in partitions(len(private)):
        for vals in itertools.product(range(b),repeat=len(shared_indices)):
            ret=[None]*r
            for i,x in zip(private,ps):ret[i]=b+x
            for i,x in zip(shared_indices,vals):ret[i]=x
            for bits in itertools.product((0,1),repeat=2):sig.append((tuple(ret),bits))
assert len(sig)==68
L=[local(r,0,ret,bits) for ret,bits in sig]
R=[local(r,1,ret,bits) for ret,bits in sig]
M2=[[glue(l,rr) for rr in R] for l in L]
assert all(M2[i][j]==(i==j) for i in range(len(sig)) for j in range(len(sig)))
assert matrixrank(M2)==68
# Secondary private-result input collision: same first length result signature,
# different nested actual len result on shared 0/1 => first signature insufficient.
r=1
def nested(side,bit):
    names,apps,terms,ds=shared(r);arg=terms if side==0 else ds
    p=2;f=f'len({arg[1]})';names[f]=p;apps.append(('len',(1,),p))
    g=f'len({f})';names[g]=bit;apps.append(('len',(p,),bit))
    return names,apps,[]
NL=[nested(0,b) for b in (0,1)];NR=[nested(1,b) for b in (0,1)]
MN=[[glue(l,rr) for rr in NR] for l in NL]
assert MN==[[True,False],[False,True]] and matrixrank(MN)==2
# Formal generated U consists of actual shared names + len(c1), len(len(c1));
# evaluate using locally recorded entries even if syntactic arg was d1.
def interface_signature(loc,side):
    names,apps,rel=loc;table={(f,aa):y for f,aa,y in apps}
    sharednames,_,terms,ds=shared(1)
    U=[names[t] for t in sharednames]
    p=table['len',(names[terms[1]],)];q=table['len',(p,)]
    U.extend([p,q])
    # canonicalize equality partition of genuine formal evaluation values
    seen={};return tuple(seen.setdefault(x,len(seen)) for x in U)
assert all((interface_signature(l,0)==interface_signature(rr,1))==glue(l,rr) for l in NL for rr in NR)
print(f"passed {15**2} actual-term fragment private-pattern joins: rank15, genuine length equations rank1; {68**2} shared-label/Boolean-bit joins rank68; actual nested interface rank2 vs first-level rank1 with two forced secondary conflicts")
# No sink: two different private-result patterns and a nested bit result.
# Full weak closure certifies one matched diagonal per first-level pattern,
# giving the robust identity-minor rank >=2; within each block another rank2.
def nested2(side,part,bit):
    r=2;ret=[3+j for j in part]
    names,apps,rel=local(r,side,ret)
    _,_,terms,ds=shared(r);arg=terms if side==0 else ds
    p=ret[0];names[f'len(len({arg[1]}))']=bit
    apps.append(('len',(p,),bit))
    return names,apps,rel
cases=[(p,b) for p in partitions(2) for b in (0,1)]
L3=[nested2(0,p,b) for p,b in cases];R3=[nested2(1,p,b) for p,b in cases]
M3=[[glue(l,rr) for rr in R3] for l in L3]
assert M3==[[i==j for j in range(4)] for i in range(4)] and matrixrank(M3)==4
print("passed non-sink actual partial-interface identity minor rank2, full weak-compatibility rank4")
