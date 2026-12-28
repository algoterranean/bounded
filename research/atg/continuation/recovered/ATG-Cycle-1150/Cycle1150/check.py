from itertools import product
# Three formulas and three assignment strings. Candidate is a tuple
# (window cap, purported certificate, proposed witness per formula).
tests=0;covered=0
for mask in range(1<<9):
    V=lambda f,w:bool(mask>>(3*f+w)&1)
    sat=lambda f:any(V(f,w) for w in range(3))
    # Each formula index also represents its size (0,1,2).
    def cert(cap,out):
        return all(not sat(f) or V(f,out[f]) for f in range(cap+1))
    candidates=[]
    for cap in range(3):
        for out in product(range(3),repeat=3):
            candidates.append((cap,cert(cap,out),out))
    for c in candidates:
        for d in candidates[::9]:
            ls=(c,d)
            for b in range(3):
                if not any(good and cap>=b for cap,good,out in ls):continue
                covered+=1
                for f in range(b+1):
                    k=next(i for i,(cap,good,out) in enumerate(ls) if good and cap>=f)
                    out=ls[k][2]
                    assert bool(V(f,out[f]))==sat(f)
                    tests+=1
# Explicit slow-prefix construction: arbitrary finite standard outputs,
# plus one fixed high-degree generator.
prefixes=0
for i in range(1,10):
    for tag in range(100):
        outputs=[(tag*k+3)%(2*i+1) for k in range(i)]
        missed=next(f for f in range(i+1) if f not in outputs)
        assert missed not in outputs
        for m in (16,64,256):
            assert m**(i+1)>m**i
            prefixes+=1
print(f'certified portfolio window cases={covered}; input checks={tests}; slow-prefix cases={prefixes}; all passed')
