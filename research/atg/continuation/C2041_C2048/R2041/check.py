from itertools import product
from fractions import Fraction
# Toy exact public seed bits plus independent hidden hard-sign bits.
# A chart node is determined before current-level signs are computed.
def experiment(r,b):
    J=r*b
    goodall=goodpath=total=0
    for public in product((0,1),repeat=J):
        for hidden in product((0,1),repeat=J):
            total+=1;keys=[];signs={};truth={}
            # Distinct round tags guarantee no cross-round stale matches here.
            past=[]
            for i in range(r):
                layer=[]
                for j in range(b):
                    ix=i*b+j
                    F=(i,(j+sum(public)+sum(past))%b)
                    layer.append(F)
                    if F not in signs:signs[F]=hidden[ix];truth[F]=(F[1]%2)
                keys.append(layer)
                # These represent earlier-round actual core values available to future keys.
                past.extend(signs[F] for F in layer)
            goodall+=all(signs[F]==v for F,v in truth.items())
            # Actual branch selection derived only from earlier chosen signs/witness proxy
            ok=True;semantic=[]
            for i in range(r):
                j=(sum(public[i*b:(i+1)*b])+sum(semantic))%b
                F=keys[i][j]
                ok &= signs[F]==truth[F]
                if signs[F]:semantic.append(F[1]+1) # canonical witness proxy
                else:semantic.append(0)
            goodpath+=ok
    assert Fraction(goodall,total)>=Fraction(1,2**J)
    assert Fraction(goodpath,total)>=Fraction(1,2**r)
    return total,goodall,goodpath
for r,b in [(2,2),(2,3),(3,2)]:
    print('toy same-level chart',r,b,experiment(r,b))
# Exact stale path failure: earlier actual path correct, J unused older keys
# all are positive. Later selects known NO among stale signs if any.
for J in [1,2,4,8]:
    total=1<<J
    survive=sum(all(bits) for bits in product((0,1),repeat=J))
    assert Fraction(survive,total)==Fraction(1,2**J)
    print('stale choices',J,'conditional survival',Fraction(survive,total))
# Finite dyadic model of exponentially decreasing amplified errors vs branch count.
checks=0
for J in [2,4,8,16,32,64]:
    for m in [4*J,8*J]:
        err=Fraction(1,2**m)
        assert Fraction(1,2**J)-J*err>0
        checks+=1
print(f'{checks} all-node survival bounds; toy signs not actual hardness or historical native core execution')
