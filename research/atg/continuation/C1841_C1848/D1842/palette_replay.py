"""Finite control: checked DAG proofs with literal nonlogical palette, K and MP.
Not an implementation of PV or its proof translator."""
import json, random

def imp(a,b): return ('->',a,b)
def isimp(a): return isinstance(a,tuple) and len(a)==3 and a[0]=='->'
def K(p,q): return imp(p,imp(q,p))
def isK(f):
    return isimp(f) and isimp(f[2]) and f[1]==f[2][2]
def ax(f): return ('ax',f)
def log(f): return ('log',f)
def mp(f,i,j): return ('mp',f,i,j)
def width(proof): return len(json.dumps(proof,separators=(',',':')).encode())
def check(proof, axioms):
    for k,line in enumerate(proof):
        mode, f, *refs = line
        if mode=='ax':
            assert not refs and f in axioms
        elif mode=='log':
            assert not refs and isK(f)
        elif mode=='mp':
            i,j=refs
            assert 0<=i<k and 0<=j<k
            assert proof[j][1]==imp(proof[i][1],f)
        else: raise AssertionError(mode)
    return proof[-1][1]

a,b,c,d='a','b','c','d'
target={a,imp(a,b),imp(b,c),imp(c,d)}
source={b,c,d,imp(b,c),imp(c,d)}
palette={
 b:[ax(a),ax(imp(a,b)),mp(b,0,1)],
 c:[ax(a),ax(imp(a,b)),mp(b,0,1),ax(imp(b,c)),mp(c,2,3)],
 d:[ax(a),ax(imp(a,b)),mp(b,0,1),ax(imp(b,c)),mp(c,2,3),ax(imp(c,d)),mp(d,4,5)],
 imp(b,c):[ax(imp(b,c))],
 imp(c,d):[ax(imp(c,d))]
}
for f,proof in palette.items(): assert check(proof,target)==f
B=max(map(len,palette.values()))

def translate(p):
    out=[]; where=[]
    for mode,f,*refs in p:
        if mode=='ax':
            start=len(out)
            for m,g,*rs in palette[f]:
                out.append((m,g,*[start+r for r in rs]))
        else:
            out.append((mode,f,*[where[r] for r in refs]))
        where.append(len(out)-1)
        assert out[where[-1]][1]==f
    assert len(out)<=B*len(p)
    return out

rng=random.Random(1842)
def tree(depth):
    return rng.choice([b,c,d,'x','y']) if not depth or rng.randrange(3)==0 else imp(tree(depth-1),tree(depth-1))
cases=lines=replayed=largest=0
for n in range(1,101):
    for _ in range(12):
        p=[ax(rng.choice(sorted(source,key=str)))]
        for _ in range(n):
            if rng.randrange(3)==0:
                p.append(ax(rng.choice(sorted(source,key=str))))
            else:
                i=rng.randrange(len(p)); known=p[i][1]
                q=tree(rng.randrange(6))
                k=len(p); p += [log(K(known,q)), mp(imp(q,known),i,k)]
                js=[j for j,line in enumerate(p[:-2]) if line[1]==q]
                if js: p.append(mp(known,js[0],k+1))
        f=check(p,source); t=translate(p)
        assert check(t,target)==f
        # generous serialization overhead bound incl. remapped variable-length indices
        assert width(t) <= (B+3)*(width(p)+2)**2
        cases+=1; lines+=len(p); replayed+=len(t); largest=max(largest,width(t))
print(f'{cases} source proofs, {lines} checked source inference/axiom lines, {replayed} replayed target lines, max serialized translated proof {largest} bytes, fixed palette max {B} lines')
