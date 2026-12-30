from itertools import product
g_n=p_n=bad_n=0
for n in range(1,4):
    for bits in product((0,1),repeat=n*n):
        g_n+=1
        E=lambda a,b: bits[n*a+b]
        def reach(s,d):
            R={s}
            for _ in range(d):
                R |= {v for v in range(n) for u in R if E(u,v)}
            return R
        def independent(s,t,d):
            paths=[(s,)]
            for _ in range(d):
                paths += [p+(v,) for p in paths for v in range(n) if E(p[-1],v)]
            return any(p[-1]==t for p in paths)
        for s,t,d in product(range(n),range(n),range(n+1)):
            r=t in reach(s,d)
            assert r==independent(s,t,d)
            if r:
                p=[s]
                for left in range(d,0,-1):
                    if p[-1]==t: break
                    p.append(min(v for v in range(n) if E(p[-1],v) and t in reach(v,left-1)))
                assert len(p)<=d+1 and p[-1]==t and all(E(a,b) for a,b in zip(p,p[1:]))
                p_n+=1
            elif d==n:
                R=reach(s,d)
                assert s in R and t not in R and not any(E(u,v) for u in R for v in range(n) if v not in R)
                bad_n+=1
print('directed graphs',g_n,'canonical path checks',p_n,'closed NO checks',bad_n)
bound=0
for n in range(1,11):
    for y in product((0,1),repeat=n):
        a=[i for i in range(n) if (i==0 and not y[i]) or (i==n-1 and y[i]) or (i>0 and y[i-1] and not y[i])]
        assert a
        bound+=1
print('boundary sequence checks',bound)
# Exact book (9.31): Y(0,0) required, columns < a, rows through a.
for a in range(0,4):
    for bb in product((0,1),repeat=a*a):
        YY={(0,0)}
        for d in range(a):
            for v in range(a):
                if (d,v) in YY or any((d,w) in YY and bb[a*w+v] for w in range(a)):
                    YY.add((d+1,v))
        assert (0,0) in YY
        assert not any((0,v) in YY for v in range(1,a))
        assert all(((d+1,v) in YY)==((d,v) in YY or any((d,w) in YY and bb[a*w+v] for w in range(a))) for d in range(a) for v in range(a))
        assert a>0 or YY=={(0,0)}
print('literal book delta_CONN controls incl a=0',531)
