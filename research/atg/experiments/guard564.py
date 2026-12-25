"""Finite check of genuine constructor facts and guard projection; not full-stage PV."""
import itertools as it

def words(D):
    return [w for d in range(D+1) for w in it.product((0,1),repeat=d)]

def algebra(D,roots):
    W=words(D); edges=0
    for root in roots:
        val={():root}
        for w in W[1:]:
            t=val[w[:-1]];e=w[-1]
            z=val[w]=2*t+e
            assert z//2==t and z%2==e
            assert (z==0)==(root==0 and not any(w))
            A=t==0;B=z.bit_length()==t.bit_length()+1
            assert A or B
            if e:assert B
            elif any(w[:-1]):assert not A and B
            else:assert B==(root!=0)
            edges+=1
    return edges

def projected(D):
    W=words(D); N=len(W);E=W[1:]
    old=set();new=set()
    # all actual E_(node,0) and B_(edge) truth combinations; genuine
    # authenticated structural implications imposed explicitly.
    for bits in it.product((False,True),repeat=N+len(E)):
        A=dict(zip(W,bits[:N]));B=dict(zip(E,bits[N:]))
        facts=all((not A[w]) if w[-1] else (A[w]==A[w[:-1]]) for w in E)
        facts &= all(not A[w[:-1]] or B[w]==bool(w[-1]) for w in E)
        if not facts:continue
        if all(A[w[:-1]] or B[w] for w in E):old.add(bits)
        if all(B[w] if w[-1] or any(w[:-1]) else B[w]==(not A[()]) for w in E):
            new.add(bits)
    assert old==new and len(old)==2
    return 2**(N+len(E)),len(old)

def main():
    edges=algebra(7,range(35));total=sum(projected(d)[0] for d in (1,2))
    counts=[len(words(d))-1 for d in (1,2,7)]
    print('L564 guard controls',edges,'ordinary actual constructor edges',total,'explicit inferred guard valuations; limits',counts,'each one base binary row')
if __name__=='__main__':main()
