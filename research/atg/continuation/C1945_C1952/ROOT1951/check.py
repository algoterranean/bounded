"""Finite literal token/annotation controls; not the nonstandard model proof."""
from itertools import product
from cryptography.hazmat.primitives.asymmetric.ed25519 import Ed25519PrivateKey
from cryptography.exceptions import InvalidSignature

sk=Ed25519PrivateKey.generate()
pk=sk.public_key()
def raw(f):return b";".join(b",".join(str(v).encode() for v in cl) for cl in f)
def msg(f,nonce):return len(raw(f)).to_bytes(4,"big")+raw(f)+nonce
def val(f,w):
    return bool(w) and all(any(abs(x)<=len(w) and w[abs(x)-1]==(x>0) for x in cl) for cl in f)
def annotation(f,z):
    if not isinstance(z,tuple) or len(z)<2:return ("U",())
    if z[0]=="Y":
        w=z[1]
        return ("Y",w) if isinstance(w,tuple) and val(f,w) else ("U",())
    if z[0]=="N" and len(z)==3:
        try: pk.verify(z[2],msg(f,z[1]));return ("N",())
        except (InvalidSignature,TypeError,ValueError): return ("U",())
    return ("U",())
positive=negative=invalid=0
families=[((1,),),((2,-1),(1,)),((1,),(-1,)),((2,),(-2,)),((),)]
for f in families:
    ws=list(product((False,True),repeat=2))
    good=[w for w in ws if val(f,w)]
    zs=[("Y",w) for w in ws]+[(),("?",b""),("N",b"x",b"y")]
    if not good:
        nonce=bytearray(b"N"*31);nonce[0]=len(raw(f))%256
        nonce=bytes(nonce)
        zs.append(("N",nonce,sk.sign(msg(f,nonce))))
    decisive=False
    for z in zs:
        t,w=annotation(f,z)
        if t=="Y":
            assert good and val(f,w);positive+=1;decisive=True
        elif t=="N":
            assert not good;negative+=1;decisive=True
        else:invalid+=1
    assert decisive
# Check lists with bounded nonce-byte lengths cannot contain a fresh
# long signed token for a new literal (finite actual dictionary example).
menus=0
for cap in range(1,24):
    for f in [((1,),(-1,))+tuple((1,-1,1) for _ in range(cap%7))]:
        nonce=b"x"*(cap+1)
        actual=("N",nonce,sk.sign(msg(f,nonce)))
        assert annotation(f,actual)[0]=="N"
        candidates=[("Y",w) for w in product((False,True),repeat=1)]
        candidates += [("N",b"x"*k,actual[2]) for k in range(cap+1)]
        assert all(annotation(f,z)[0]=="U" for z in candidates)
        menus+=1
print({"actual_valid_yes":positive,"actual_valid_no":negative,
       "wrong_annotation_unknown":invalid,"bounded_menu_controls":menus})
