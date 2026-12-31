from source3244 import *
# Tiny genuine NW-style coordinate probes; output outside the range.
J=[(0,1),(1,2),(2,3),(0,3),(0,2)]
n=4;m=len(J);bs=list(product((0,1),repeat=m))
def nw(x):return tuple(x[i]^x[j]for i,j in J)
images={nw(x)for x in product((0,1),repeat=n)}
b=next(b for b in bs if b not in images)
queries=0;stopped=0;passings=0;traces=set()
for x in product((0,1),repeat=n):
 E,ep=carrier(x,b);dec=decode_carrier(E,ep,n,m);assert dec==(x,b)
 prefix=[];used=[]
 for _ in range(m):
    # Actual adaptive query order depends on physical prior packet lengths.
    i=(sum(map(len,prefix))+sum(x)+sum(b))%m
    while i in used:i=(i+1)%m
    used.append(i);F,a=coord_formula(x,J,b,i);z,ok=real_reply(E,ep,n,F,a)
    expect=nw(x)[i]==b[i];assert ok==expect==N.raw_verify(F,a);queries+=1
    if not ok:stopped+=1;break
    passings+=1;prefix.append(z)
 else:raise AssertionError('outside-range output passed all coordinates')
 traces.add(tuple(used))
print('actual dead-carrier seed/output decoding',16,'coordinate Q',queries,'passing',passings,'mismatch stops',stopped,'adaptive paths',len(traces),'real code bits',len(E),flush=True)
# Actual padding and product range witness equivalence, at proper widths.
E,ep=carrier((),());checks=0;packet=[]
for l in (2,3,4):
 for x in product((0,1),repeat=l):
    b=g(x);bad=b[:-1]+(1-b[-1],)
    for tail in [(),(1,0,1),(0,)*l**2]:
      for y in (b,bad):
        F=padded_formula(y,tail);a=y+tail
        z,ok=real_reply(E,ep,len(tail)+1,F,a)
        base=padded_formula(y,())
        assert ok==bool(N.raw_verify(base,y))==bool(y==b)
        assert N.raw_verify(F,a)==N.raw_verify(base,a[:l+1])
        checks+=1
        if x==(0,)*l and y==b:packet.append((l,len(tail),len(F),len(z),len(O.fields(z)[3])))
print('actual free-pad Q equivalences',checks,'(core seed,tail,raw bits,packet bits,clock bits)',packet,flush=True)
checks=0
for t in (1,2,4):
 for misses in product((0,1),repeat=t):
    bs=[(0,0,int(v))for v in misses];F=product_formula(bs);a=sum(bs,())
    z,ok=real_reply(E,ep,1,F,a)
    assert ok==(not any(misses))
    assert sum(not N.raw_verify(padded_formula(b,()),b)for b in bs)==sum(misses)
    checks+=1
print('actual parallel preimage Q and missing-block counts',checks,flush=True)
