from pathlib import Path
from itertools import product
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1553_C1560"/"D1553"/"factory.py"
sp=importlib.util.spec_from_file_location("a1605_native",P)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
enc,mark,unmark,verify,parse=A.enc,A.mark,A.unmark,A.verify,A.parse
fixtures=[
    (((0,1),),),
    (((0,0),),((0,1),)),
    (((0,0),(0,1)),),
    ((),),
    (((0,1),(1,1)),((0,0),(1,1))),
    (((0,1),),((0,0),),((1,1),(1,0))),
]
runs=prefixes=upgrades=negative=provider=0
for clauses in fixtures:
    X=enc(clauses)
    m=max(1,A.width(parse(X)))
    T=enc(tuple(((j,0),(j,1))for j in range(m)))
    E,run,(dec,b)=A.make((T,X),(1,0))
    G0=A.F(0,dec[0]);G=A.F(1,dec[1])
    assert G0!=G
    sig,t=run(G0);runs+=1;assert sig
    first=mark((0,)*(m+1));assert verify(G0,first)
    sig,t=run(G);runs+=1;assert not sig
    assert not verify(G,())
    satw=A.allw(X)
    # External semantic separate YES choices all on identical physical T record.
    saw=False
    for y in product((0,1),repeat=m):
        wy=mark((0,)+y);assert verify(G0,wy)
        xw=mark(y[:A.width(parse(X))])
        gx=mark((0,)+unmark(xw))
        assert (verify(X,xw)==verify(G,gx))
        u=verify(G,gx);saw|=u;upgrades+=u;prefixes+=1
    assert saw==bool(satw)
    negative+=not saw
    # A separately frozen YES-sign fixture with a genuine external witness;
    # this is not a serialized implementation of the general provider.
    if satw:
        E2,run2,(dec2,b2)=A.make((T,X),(1,1))
        G2=A.F(1,dec2[1])
        sig,_=run2(G2);runs+=1;assert sig
        assert verify(G2,mark((0,)+unmark(satw[0])))
        provider+=1
print(dict(fresh_native_runs=runs,genuine_prefix_choices=prefixes,delayed_upgrades=upgrades,negative_payloads=negative,positive_provider_controls=provider))
