"""G2060 independent construction of the exact G2020 extension gate lists.
Compare their literal-masked base/goal tables with actual physical D2010 output
and original G2020 receipt metadata. This is finite corroboration, not proof."""
import sys,itertools,random
from pathlib import Path
base=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(base/'C2017_C2024/G2020'))
from proof import S,N,forward,backward,actual_receipt,transform
def lits(v,b):return (v+1)*(1 if b else -1)
def neg(l):return -l
def idx(l):return 2*(abs(l)-1)+int(l>0)
def mask(c):
    x=0
    for l in c:x|=1<<idx(l)
    return x
def pack(w,fs):
    out=0
    for x in reversed(fs):
        assert 0<=x<1<<w
        out=x+(out<<w)
    return out
def slot(w,p,i):return (p>>(w*i))&((1<<w)-1)
def gate_clauses(g):
    k,o,*v=g;o+=1
    if k=='copy':
        s=v[0]+1
        return [[-o,s],[o,-s]]
    if k=='first':
        return [[-o,-v[0]],[o,v[0]]]
    if k=='next':
        p,l=v;p+=1
        return [[-o,-l],[-o,p],[o,-p,l]]
    assert k=='zero' and not v
    return [[-o]]
def gates(C,rev=False):
    n=S.width(C);L=sum(map(len,C));names=[v for c in C for v,b in c]
    if rev:
        return [('copy',v,n+names.index(v)) if v in names else ('zero',v) for v in range(n)]
    gs=[('copy',n+i,v) for i,v in enumerate(names)]
    i=0
    for c in C:
        for j,(v,b) in enumerate(c):
            o=n+L+i;t=lits(n+i,b)
            gs.append(('first',o,t) if j==0 else ('next',o,o-1,t))
            i+=1
    return gs
def inputs(g):
    k,o,*v=g
    return [] if k=='zero' else [v[0]] if k=='copy' else [abs(v[0])-1] if k=='first' else [v[0],abs(v[1])-1]
def extend(gs,a,live):
    a=dict(a);live=set(live)
    for g in gs:
        k,o,*v=g
        assert o not in live and set(inputs(g))<=live
        val=lambda l:bool(a[abs(l)-1])==(l>0)
        a[o]=a[v[0]] if k=='copy' else not val(v[0]) if k=='first' else bool(a[v[0]]) and not val(v[1]) if k=='next' else False
        live.add(o)
    return a
def masked(c,a):return any(bool(a.get(abs(l)-1,False))==(l>0) for l in c)
def as_raw_masks(C,off):return [mask([lits(off+v,b) for v,b in c]) for c in C]
P,q,rr=S.compile_source(('start',),S.sparse_step)
cases=[(),((),),(((0,1),),),(((1,0),(1,1),(1,0)),),(((2,1),),((0,0),(2,1))),(((0,1),(0,1)),((0,0),))]
r=random.Random(2060)
for _ in range(13):
    n=r.randrange(1,4)
    cases.append(tuple(tuple((r.randrange(n),r.randrange(2)) for _ in range(r.randrange(0,4))) for _ in range(r.randrange(0,3))))
proof_rows=gate_rows=assignment_checks=positive=steps=0
for C in cases:
    F=N.encode_formula(C);K,t=S.native(P,F);D=S.rawparse(K);assert D==S.spec(C)[0]
    n,L,FF,KK,fd,bd,*_=transform(C);steps+=t
    for rev,fn in [(False,forward),(True,backward)]:
        gs=gates(C,rev)
        rawbase=D if rev else C;rawgoal=C if rev else D
        srcOff=n if rev else 0;dstOff=0 if rev else n
        basemasks=as_raw_masks(rawbase,srcOff)+[mask(c) for g in gs for c in gate_clauses(g)]
        go=masks=as_raw_masks(rawgoal,dstOff)
        receipt,refs=fn(C)
        assert actual_receipt(F,K,receipt,refs,rev)
        assert [mask(c) for c in receipt.base+receipt.defs]==basemasks
        assert [mask(receipt.lines[i]) for i in refs]==go
        fields=[x for i,c in zip(refs,go) for x in (i,c)]
        w=max([1]+[x.bit_length() for x in basemasks+fields])
        b=pack(w,basemasks);g=pack(w,fields)
        assert all(slot(w,b,i)==x for i,x in enumerate(basemasks))
        assert all(slot(w,g,2*i+1)==x for i,x in enumerate(go))
        for a in itertools.product((0,1),repeat=min(S.width(rawbase),10)):
            if len(a)!=S.width(rawbase):continue
            live=list(range(srcOff,srcOff+len(a)))
            E=extend(gs,dict(zip(live,a)),live)
            assert all(masked(c,E) for gate in gs for c in gate_clauses(gate))
            assert [E[i] for i in live]==list(a)
            if N.raw_verify(N.encode_formula(rawbase),a):
                out=tuple(int(E.get(i+dstOff,False)) for i in range(S.width(rawgoal)))
                assert N.raw_verify(N.encode_formula(rawgoal),out)
                if not rev:assert out==S.forward(C,a)
                else:assert out==S.backward(C,a)
                positive+=1
            assignment_checks+=1
        proof_rows+=len(receipt.lines);gate_rows+=len(gs)
print('actual physical D2010 raw cases',len(cases),'steps',steps,'direction receipts',2*len(cases),'proof rows',proof_rows,'ordered gates',gate_rows,'gate assignments',assignment_checks,'positive exact witness transports',positive)
