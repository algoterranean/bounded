"""Literal raw-token occurrence coverage and original EF root fold binding.
No use of a SAT oracle or model-internal decoder assumption in the control."""
from pathlib import Path
import sys,gzip
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2537_C2544/D2538'))
import ef_signed as E

def occurrences(raw):
    assert raw and raw[-1]==1 and (len(raw)-1)%3==0
    ts=[4*raw[i]+2*raw[i+1]+raw[i+2] for i in range(0,len(raw)-1,3)]
    i=0;clauses=[]
    while i<len(ts):
        start=i;assert ts[i]==0;i+=1;row=[]
        while i<len(ts) and ts[i]!=1:
            pos=i-start;assert ts[i] in (2,3);sign=int(ts[i]==2);i+=1
            j=i
            while i<len(ts) and ts[i]==4:i+=1
            assert i>j and i<len(ts) and ts[i]==5
            name=i-j-1;i+=1
            row.append((pos,name,sign))
        assert i<len(ts);i+=1
        clauses.append((start,i-start,row))
    return clauses

def read_arena(proof):
    D=E.N.Decode(proof);nodes=[]
    for _ in range(D.nat()):
        op=D.nat();args=tuple(D.nat() for _ in range(E.arity[op]))
        assert op==2 or all(0<=j<len(nodes) for j in args)
        nodes.append((op,*args))
    lines=[]
    for _ in range(D.nat()):
        f=D.nat();r=D.nat();D.counted(D.nat)
        if r==100:D.nat();D.lit();D.lit()
        else:
            for _ in E.vars_rule(r):D.nat()
        lines.append(f)
    terminal=D.nat()
    assert D.done() and nodes[lines[terminal]][0]==3
    return nodes,nodes[lines[terminal]][1]

def match_root(raw,nodes,root):
    clauses=occurrences(raw);ptr=root;checks=0;occs=0
    assert len(clauses)==len(E.N.parse_raw(raw))
    for start,ln,row in clauses:
        assert nodes[ptr][0]==5
        _,cl,ptr=nodes[ptr];checks+=1
        got=set()
        while nodes[cl][0]==4:
            _,lit,cl=nodes[cl];sign=1
            if nodes[lit][0]==3:sign=0;lit=nodes[lit][1]
            assert nodes[lit][0]==2 and nodes[lit][1]>0
            got.add((nodes[lit][1]-1,sign));checks+=1
        assert nodes[cl]==(0,)
        want={(name,sign) for _,name,sign in row}
        assert got==want
        for pos,name,sign in row:
            assert (name,sign) in got;checks+=1;occs+=1
        checks+=1
    assert nodes[ptr]==(1,)
    return len(clauses),occs,checks+1

def exercise(label,raw,proof):
    nodes,root=read_arena(proof)
    print(label,match_root(raw,nodes,root))
    try: match_root(raw,nodes,0)
    except AssertionError:pass
    else:raise AssertionError("wrong root accepted")

tiny=root/'C2561_C2568/R2561'
exercise('tiny',(tiny/'tiny.raw.bits').read_bytes(),(tiny/'tiny.ef.bits').read_bytes())
large=root/'C2537_C2544/D2538'
exercise('stored-affine',gzip.decompress((large/'m3-full.raw.gz').read_bytes()),
         gzip.decompress((large/'m3-full.ef.gz').read_bytes()))
# Independent duplicate, tautological row and empty formula fixtures.
def raw_rows(rows):
    ts=[]
    for row in rows:
        ts.append(0)
        for n,s in row:ts += [2 if s else 3]+[4]*(n+1)+[5]
        ts.append(1)
    return bytes([b for t in ts for b in ((t>>2)&1,(t>>1)&1,t&1)]+[1])
for label,rows in [('duplicate-tautology',[[(0,1),(0,1),(0,0),(3,1)]]),
                   ('empty',[]),('empty-clause',[[]])]:
    raw=raw_rows(rows)
    A=E.Aren();cnf=E.N.parse_raw(raw)
    node=A.conjoin([A.clause(A.forms(c)) for c in cnf])
    print(label,match_root(raw,A.nodes,node))
