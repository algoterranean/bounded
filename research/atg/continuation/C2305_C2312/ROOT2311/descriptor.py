from pathlib import Path
from itertools import combinations,product
from math import prod
import random
# Reuse actual literal normalization and portfolio's raw parser, not the
# heavy physical replay body.
p=Path(__file__).with_name('control.py')
exec(p.read_text().split('rng=random.Random(2311)')[0])
def monomials(t):return [a for d in range(4) for a in combinations(range(t),d)]
def norm_non_taut(C):
    return sorted(c for c in {tuple(sorted(set(cl))) for cl in C} if not any((i,1-b) in c for i,b in c))
def multiply_cl(cl,conv):
    poly={():1}
    for i,b in cl:
        j=conv(i);f={(j,):1} if b==0 else {():1,(j,):-1}
        out={}
        for a,x in poly.items():
            for bb,y in f.items():
                t=tuple(sorted(set(a)|set(bb)));out[t]=out.get(t,0)+x*y
        poly=out
    return poly
def run_desc(Fs,b,ev):
    blocks=[(a,t-a) for t in range(1,b+1) for a in (range(t) if ev else (0,))]
    widths={(a,l):len(monomials(a+l)) for a,l in blocks}
    total=sum(widths.values());cols=[]
    for a,l in blocks:
        for s in product((0,1),repeat=a+l):
            feature=[]
            for aa,ll in blocks:
                feature += [prod(s[i] for i in m) if (aa,ll)==(a,l) else 0 for m in monomials(aa+ll)]
            cols.append((a,l,s,feature))
    cells=0
    for F in Fs:
        C=norm_non_taut(raw.parse(F));n=raw.width(raw.parse(F));u=[]
        for a,l in blocks:
            conv=lambda i: i if i<a else a+(i-a)%l
            P={m:0 for m in monomials(a+l)}
            for cl in C:
                for m,x in multiply_cl(cl,conv).items():P[m]+=x
            u += [P[m] for m in monomials(a+l)]
        assert len(u)==total
        for a,l,s,v in cols:
            z=tuple(s[i] if i<a else s[a+(i-a)%l] for i in range(n))
            c=sum(not any(z[j]==bit for j,bit in cl) for cl in C)
            assert c==sum(x*y for x,y in zip(u,v))
            assert (c==0)==Q.val(F,Q.mark(z))
            cells+=1
    return total,len(cols),cells
rng=random.Random(718)
Fs=[]
# Mix raw wide padded variable names and long clauses; normalize exactly.
for _ in range(25):
    n=rng.randrange(1,18)
    C=[tuple((rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(0,8))) for _ in range(rng.randrange(0,6))]
    C.append(((n-1,0),(n-1,1)))
    Fs.append(normalize(enc(C))[0])
for ev in (False,True):
    print('actual normalized descriptor additive factors', 'eventual' if ev else 'periodic',run_desc(Fs,4,ev))
