"""Replay actual literal arena rows and proof-line values under completed
extension assignments. Exact normalized addressing and tiny beta encoding."""
from pathlib import Path
import sys,gzip,math
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2537_C2544/D2538'))
import ef_signed as E

def extract(raw,proof):
    D=E.N.Decode(proof)
    nodes=[]
    for _ in range(D.nat()):
        op=D.nat()
        args=tuple(D.nat() for _ in range(E.arity[op]))
        if op not in (0,1,2):
            assert all(0<=j<len(nodes) for j in args)
        nodes.append((op,*args))
    cnf=E.N.parse_raw(raw);n=max((abs(l) for C in cnf for l in C),default=0)
    gates=[];lines=[]
    for _ in range(D.nat()):
        f=D.nat();r=D.nat();prem=D.counted(D.nat)
        assert f<len(nodes)
        if r==100:
            z,x,y=D.nat(),D.lit(),D.lit()
            assert z==n+len(gates)+1 and 0<abs(x)<z and 0<abs(y)<z
            gates.append((x,y))
        else:
            for _ in E.vars_rule(r): D.nat()
        lines.append(f)
    end=D.nat();assert D.done() and end<len(lines)
    return n,gates,nodes,lines,lines[end],cnf

def normal(row):
    op,*args=row
    return op,(args[0]+1 if op>=3 else 0),(args[1]+1 if op>=4 else 0),(args[0] if op==2 else 0)

def ordinary(row,values,assignment):
    op,*args=row
    if op==0:return False
    if op==1:return True
    if op==2:return bool(assignment[args[0]])
    x=values[args[0]]
    if op==3:return not x
    y=values[args[1]]
    return (x or y,x and y,not x or y,x==y)[op-4]

def arithmetic(op,x,y,v):
    return int(op==1 or op==2 and v==1 or op==3 and x!=1 or
      op==4 and (x==1 or y==1) or op==5 and x==1 and y==1 or
      op==6 and (x!=1 or y==1) or op==7 and ((x==1)==(y==1)))

def encode_beta(vals):
    if not vals:return 0,1
    c=math.factorial(len(vals))*(max(vals)+1)
    a,p=0,1
    for i,v in enumerate(vals):
        m=1+(i+1)*c
        a+=p*((v-a)*pow(p,-1,m)%m);p*=m
    return a,c
def beta(a,c,i):return a%(1+(i+1)*c)

def exercise(label,raw,proof,seeds):
    n,gates,nodes,lines,terminal,cnf=extract(raw,proof)
    rows=[normal(r) for r in nodes]
    checks=0
    if len(rows)<1000:
        tabs=[encode_beta(list(col)) for col in zip(*rows)]
        for i,row in enumerate(rows):
            assert tuple(beta(a,c,i) for a,c in tabs)==row;checks+=4
    for seed in range(seeds):
        v=[0]+[((j*2654435761+seed*127)>>(seed%7))&1 for j in range(1,n+1)]
        for x,y in gates:
            v.append(int(v[abs(x)]==int(x>0) and v[abs(y)]==int(y>0)))
        w=[0];direct=[]
        for i,(op,l,r,x) in enumerate(rows):
            assert l<=i and r<=i
            w.append(arithmetic(op,w[l],w[r],v[x]))
            direct.append(ordinary(nodes[i],direct,v))
            assert w[-1]==direct[-1]
            checks+=2
        if len(rows)<1000:
            a,c=encode_beta(w)
            for i,z in enumerate(w):assert beta(a,c,i)==z;checks+=1
        for f in lines: assert w[f+1]==1;checks+=1
        sat=all(any(v[abs(l)]==int(l>0) for l in cl) for cl in cnf)
        assert w[terminal+1]==int(not sat)==1;checks+=1
    print(label,'base',n,'extensions',len(gates),'arena',len(nodes),'lines',len(lines),'checks',checks)

tiny=root/'C2561_C2568/R2561'
exercise('tiny',(tiny/'tiny.raw.bits').read_bytes(),(tiny/'tiny.ef.bits').read_bytes(),8)
large=root/'C2537_C2544/D2538'
exercise('stored-affine',gzip.decompress((large/'m3-full.raw.gz').read_bytes()),gzip.decompress((large/'m3-full.ef.gz').read_bytes()),4)
