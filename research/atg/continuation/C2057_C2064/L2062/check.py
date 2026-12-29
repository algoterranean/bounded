from itertools import product
counts=dict(pass_all=0, upgrade2=0, upgrade3=0, wrong2=0, wrong3=0)
sources=0
# Three raws, two assignments. Full earlier response changes challenge
# via adaptive deterministic profile; no actual SAT hidden in literal sign.
for masks in product(range(4),repeat=3):
    def V(f,w): return bool(masks[f] & (1<<w))
    def actual(f): return bool(masks[f])
    for aux in (None,0,1):
        for profile in product(range(6),repeat=3):
            first,w1=divmod(profile[0],2)
            chosen=next((w for w in [w1,aux] if w is not None and V(first,w)),None)
            first_sign=chosen is not None
            assert first_sign or not V(first,w1)
            good2=good3=0
            for s2,s3 in product((0,1),repeat=2):
                seen={first:(first_sign,chosen)}
                hist=2*first+int(first_sign)+(chosen or 0)
                result='pass_all'
                for t,s in [(2,s2),(3,s3)]:
                    f,w=divmod((profile[t-1]+hist)%6,2)
                    if f in seen:
                        sign,a=seen[f]
                        if sign: assert V(f,a)
                        elif V(f,w):
                            assert f==first and chosen is None and not V(first,w1)
                            assert aux is None or not V(first,aux)
                            result=f'upgrade{t}';break
                    else:
                        sign=bool(s)
                        if sign!=actual(f):
                            result=f'wrong{t}'; break
                        a=next((a for a in (0,1) if V(f,a)),None)
                        seen[f]=(sign,a)
                        if sign:assert a is not None and V(f,a)
                    hist=(hist*3+4*f+int(sign)+(a or 0)+w)%6
                counts[result]+=1
                if result!='wrong2':good2+=1
                if not result.startswith('wrong'):good3+=1
            assert good2>=2 and 2*good3>=good2 and good3>=1
            sources+=1
print('ideal adaptive sources',sources,'dialogues',4*sources,counts)
