"""Independent actual local ripple-carry projection controls."""
from pathlib import Path
C=Path(__file__).resolve().parents[2]
e={'__file__':str(Path(__file__).resolve().parent/'check.py')}
exec(Path(e['__file__']).read_text().split('for k,b in ((2,1)')[0],e)
transition,ev=(e[k] for k in ('transition','ev'))
p=C/'C2217_C2224/G2220/check.py'
g={'__file__':str(p)}
exec(p.read_text().split('for m in (3,4,8,12,24,48)')[0],g)
Circuit,N,bits=(g[k] for k in ('Circuit','N','bits'))
exact=rawchecks=0
for W in range(1,6):
    bit=0;old=list(range(1,W+1));new=list(range(W+1,2*W+1))
    P=transition(old,new,bit)
    c=Circuit(1+2*W);carry=bit;eq=[]
    for a,z in zip(old,new):
        s=c.gate((a,carry),lambda a,b:a^b)
        eq.append(c.gate((s,z),lambda a,b:a==b))
        carry=c.gate((a,carry),lambda a,b:a&b)
    c.C.extend(((j,1),) for j in eq)
    raw=c.raw()
    for x in range(1<<(1+2*W)):
        a=c.assignment(bits(1+2*W,x))
        ok=all(a[j] for j in eq)
        assert ok==(ev(P,x)==0);exact+=1
        if W<=3:
            assert N.raw_verify(raw,a)==ok;rawchecks+=1
print('actual gate projection exact rows',exact,'historical raw transition checks',rawchecks)
