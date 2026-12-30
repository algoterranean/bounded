"""Extract literal extension schedules from the already verified EF artifacts;
test beta-coded descriptor and valuation semantics on ordinary assignments."""
from pathlib import Path
import sys,gzip,math
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'C2537_C2544/D2538'))
import ef_signed as E

def extract(raw, proof):
    D=E.N.Decode(proof)
    for _ in range(D.nat()):
        op=D.nat()
        for _ in range(E.arity[op]): D.nat()
    n=max((abs(l) for C in E.N.parse_raw(raw) for l in C),default=0)
    gates=[]
    for _ in range(D.nat()):
        D.nat(); r=D.nat(); D.counted(D.nat)
        if r==100:
            z,x,y=D.nat(),D.lit(),D.lit()
            assert z==n+len(gates)+1 and 0<abs(x)<z and 0<abs(y)<z
            gates.append((abs(x),abs(y),int(x>0),int(y>0)))
        else:
            for _ in E.vars_rule(r): D.nat()
    D.nat(); assert D.done()
    return n,gates

def encode_beta(vals):
    # pairwise coprime moduli 1+(i+1)c, for every i<len(vals);
    # c multiple of all pairwise index differences and > max entry.
    if not vals:return 0,1
    c=math.factorial(len(vals))*(max(vals)+1)
    a,p=0,1
    for i,v in enumerate(vals):
        m=1+(i+1)*c
        a+=p*((v-a)*pow(p,-1,m)%m);p*=m
    return a,c

def beta(a,c,i):return a%(1+(i+1)*c)

def exercise(label,raw,proof,patterns):
    n,gates=extract(raw,proof)
    G=[encode_beta(list(col)) for col in zip(*gates)]
    checks=0
    for i,row in enumerate(gates):
        assert tuple(beta(a,c,i) for a,c in G)==row
        checks+=4
    for seed in range(patterns):
        old=[0]+[((j*2654435761+seed*127)>>(seed%7))&1 for j in range(1,n+1)]
        val=old[:]
        for l,r,s,t in gates:val.append(int(val[l]==s and val[r]==t))
        oa,oc=encode_beta(old);a,c=encode_beta(val)
        for j in range(n+1):assert beta(a,c,j)==beta(oa,oc,j);checks+=1
        for i,(l,r,s,t) in enumerate(gates):
            assert beta(a,c,n+i+1)==int(beta(a,c,l)==s and beta(a,c,r)==t)
            checks+=1
    print(label,'base',n,'actual extensions',len(gates),'checks',checks)

tiny=root/'C2561_C2568/R2561'
exercise('tiny', (tiny/'tiny.raw.bits').read_bytes(),(tiny/'tiny.ef.bits').read_bytes(),8)
large=root/'C2537_C2544/D2538'
exercise('stored-affine',gzip.decompress((large/'m3-full.raw.gz').read_bytes()),
         gzip.decompress((large/'m3-full.ef.gz').read_bytes()),4)
