from itertools import product
checks=rows=0
for bits in product((0,1),repeat=12):
    V=lambda x,w: bool(bits[4*x+w])
    C=[not any(V(x,w) for w in range(4)) for x in range(3)]
    for D in product((False,True),repeat=3):
        errors=[]
        for x in range(3):
            ws=[w for w in range(4) if V(x,w)]
            if C[x]==D[x]:continue
            if D[x]:
                assert ws and V(x,ws[0])
                errors.append((x,ws[0]))
            else:
                assert not ws
                errors.append((x,None))
            rows+=1
        assert [x for x,w in errors]==[x for x in range(3) if C[x]!=D[x]]
        assert len(set(x for x,w in errors))==len(errors)
        checks+=1
print("exhaustive finite verifier/comparator assignments:",checks)
print("actual mismatch rows with correct polarity and witness:",rows)
