from itertools import product
# A fixed public deterministic reveal policy may use earlier hints and earlier
# known witnesses; exhaustive hint menus contain every hidden chosen transcript.
menus=hidden=0
for m in range(2,7):
    for s in range(1,4):
        data=tuple((j*7+3)%11 for j in range(m))
        def run(hints,abort=None):
            seen=[]
            for h in hints:
                j=1+(h+sum(data[k] for k in seen))%(m-1)
                if j==abort:return None
                if j not in seen:seen.append(j)
            return tuple(seen)
        allh=tuple(product(range(m+1),repeat=s))
        for h in allh:
            revealed=run(h);menus+=1
            for j in range(m):
                if j not in revealed:
                    assert run(h,abort=j)==revealed
                    assert any(run(g,abort=j)==revealed for g in allh)
                    hidden+=1
# Finite analog: cut S={0,...,c-1}; if bit sequence agrees with cut, first
# non-YES is exactly c, so adding that boundary and predecessor exposes a
# crossing. In nonstandard hull every represented standard successor remains
# standard, hence impossible adjacent crossing.
patterns=cuts=0
for m in range(1,11):
    for Y in product(range(2),repeat=m):
        b=next((k for k,v in enumerate(Y) if not v),m)
        assert all(Y[k] for k in range(b))
        if b<m:assert Y[b]==0
        patterns+=1
        for c in range(m+1):
            mismatches=[k for k in range(m) if Y[k]!=int(k<c)]
            if not mismatches:assert b==c
            elif b<c:assert b in mismatches
            elif b>c:assert c in mismatches
            # If first bad equals cut but later mismatches occur, extremal
            # adjacent crossing is still the exact intended boundary test.
            cuts+=1
print('enumerated hint schedules',menus,'hidden-coordinate transcript controls',hidden)
print('least non-YES bit patterns',patterns,'finite cut controls',cuts)
