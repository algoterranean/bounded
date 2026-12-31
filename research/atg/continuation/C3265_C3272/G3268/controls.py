"""Actual local menu with repeated range exclusions and canonical gate witnesses."""
from pathlib import Path
import sys
from itertools import product
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C3257_C3264/G3260'))
from lift3260 import *
from source3244 import product_formula,g
seeds=tuple(product((0,1),repeat=2))
images=tuple(g(x)for x in seeds)
outs=tuple(b for b in product((0,1),repeat=3) if b not in images)
def signed_menu(bs):
    C=[]
    for j,b in enumerate(bs):
        sh=3*j
        C+=xor_gate(sh,sh+1,sh+2)+[((sh+i,v),)for i,v in enumerate(b)]
    return tuple(C)
def assignment(bs,preimages):
    # one canonical preimage per DISTINCT output; duplicate slots expand literally.
    return tuple(v for b in bs for v in g(preimages[b]))
E,ep=carrier((0,1),outs[0]); prefix=[];total=0;pr_count=0;pb=0;rb=0;miss0=0
# passing prefixes, varying menu based on actual packed reply
for stage in range(3):
    j=(sum(map(len,prefix))+stage)%4
    bs=(images[j],images[(j+1)%4],images[j],images[j])
    C=signed_menu(bs);f=raw(C)
    a=assignment(bs,{b:b[:2]for b in set(bs)})
    assert f==product_formula(bs) and N.raw_verify(f,a)
    z,ok=real_reply(E,ep,2,f,a);assert ok
    prefix.append(z);total+=1
# adaptive blocked menu: same missing output repeated in many positions.
j=(sum(map(len,prefix))+sum(O.unmark(O.fields(prefix[-1])[4])))%4
neg=outs[j]
bs=(images[j],neg,images[(j+1)%4])+ (neg,)*5
C=signed_menu(bs);F=raw(C);D=list(dict.fromkeys(bs))
assert F==product_formula(bs)
assert sum(b in outs for b in bs)==6
assert sum(b in outs for b in D)==1
# exact local ER lift of conjunction to itself via literal aliases (identity output)
# miter core + falsifier flags for all clauses; use existing checked RUP expansion.
from lift3260 import Proof,signed,from_signed
src=signed(C);base0=list(src);flags=[]
for clause in src:
    k=3*len(bs)+len(flags)+1;flags.append(k)
    base0 +=[(-k,-l)for l in clause]+[(k,)+tuple(clause)]
last=len(base0);base0.append(tuple(flags));P0=Proof(base0,last)
units=[P0.rup((-f,))for f in flags];cur=last
for f,nu in zip(flags,units):
    if f in P0.db[cur]:cur=P0.res(cur,nu,f)
assert not P0.db[cur]
mitraw=tuple(N.encode_formula(from_signed(base0)))+(1,)
pr=encode_proof(P0.rec,cur)
assert check_er_native(mitraw,pr) and not check_er_native(mitraw,pr[:-1])
# reject every literal assignment to the negative component; transport to full menu
for t in product((0,1),repeat=3):
    a=tuple(v for b in bs for v in (t if b==neg else b))
    assert not N.raw_verify(F,a)
    z,ok=real_reply(E,ep,2,F,a);assert not ok;total+=1
# NP-style positive guess of all but one distinct value; remaining necessarily outside.
guesses=0;rejected=0
for a in D:
    rest=[b for b in D if b!=a]
    if all(b in images for b in rest):
        assert a==neg;guesses+=1
    else:rejected+=1
assert guesses==1
print('actual genuine Q',total,'passing prefix',len(prefix),'menu positions',len(bs),'distinct',len(D),'missing positions',6,'distinct missing',1,'proof records',len(P0.rec),'proof bits',len(pr),'miter bits',len(mitraw),'positive certificate guesses',guesses,'rejected',rejected,flush=True)
