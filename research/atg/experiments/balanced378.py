"""Actual v1 serialization/trace and full marked prefix count controls.
The finite test checks concrete balanced layouts, not the asymptotic lower bound."""
from pathlib import Path
from itertools import product
from random import Random
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/"baseline"/"Track_A"))
from checks import table,read_table,run,V,cnf,word
rng=Random(378)
def counts(bits):
    c=0; out=[0]
    for x in bits:
        c+=(x=="1");out.append(c)
    return out
tables=0; rowfields=0; prefixbits=0; subpromise=0
for W in (8,16,32):
    t=W.bit_length()-1; q=W*W; b=(q+1).bit_length();h=(q.bit_length()-1)//4;k=t//2
    B=[v for v in range(q) if v.bit_count()==t]
    assert len(B)>=(k+1)*W
    labels=[B[j*W:(j+1)*W] for j in range(k+1)]
    used=set(sum(labels,[]))|{0}
    unused=iter(x for x in range(1,q) if x not in used)
    trie={"":next(unused)}
    for n in range(1,h+1):
        for z in product("01",repeat=n):trie["".join(z)]=next(unused)
    for z in trie:
        if z: assert not V(z,"") # finite widths here have h<6
    for mode in range(3):
        perms=[]
        for j in range(k):
            x=list(range(W));rng.shuffle(x);perms.append(x)
        if mode==2:
            # independent pairs in one layer, choose each swap independently.
            perms[0]=list(range(W))
            ss=[rng.randrange(2) for _ in range(W//2)]
            for i,s in enumerate(ss):
                if s:perms[0][2*i],perms[0][2*i+1]=perms[0][2*i+1],perms[0][2*i]
            for i,s in enumerate(ss):
                a=word(labels[1][2*i],b); d=word(labels[1][2*i+1],b)
                bit=next(j for j in range(b) if a[j]!=d[j])
                got=word(labels[1][perms[0][2*i]],b)[bit]!=a[bit]
                assert got==bool(s);subpromise+=1
        mapping={labels[j][i]:labels[j+1][perms[j][i]] for j in range(k) for i in range(W)}
        inv={n:z for z,n in trie.items()}
        def trans(s,i,a,c):
            if s==0: return (trie[""],a,c,2,1,1,0)
            if s in inv:
                z=inv[s]
                if i==3:return (q if not z else q+1,a,c,1,1,1,0)
                if i in (1,2):
                    if len(z)==h:return (labels[0][0],a,c,1,1,1,0)
                    return (trie[z+str(i-1)],a,c,2,1,1,0)
            if s in mapping:return (mapping[s],a,c,1,1,1,0)
            return (q+1,a,c,1,1,1,0)
        code=table(q,trans); assert read_table(code)
        F=cnf([[1,-1]])
        assert len(F)>h and V(F,"0")
        assert run(code,"")== (True,"",2)
        assert run(code,F)==(False,"",h+2+k+1)
        x=0
        for perm in perms:x=perm[x]
        # independently trace actual serialized rows to the live endpoint.
        _,rules=read_table(code);state=0;ip=0;raw=[0]+[int(c)+1 for c in F]+[3]
        for step in range(1,h+2+k+1):
            dest,*acts=rules[((state*4+raw[ip])*3)*3]
            assert acts[:2]==[0,0] and acts[-1]==0
            ip=max(0,min(len(raw)-1,ip+acts[2]-1));state=dest
        assert state==labels[k][x]
        # prefix counts by fixed completed block weights plus partial lookup.
        out=counts(code+"1"); calc=[0]; prior=0
        def push(block,known):
            nonlocal_dummy=None
            assert block.count("1")==known
            base=calc[-1]
            calc.extend(base+y for y in counts(block)[1:])
        push(code[:q+1],q)
        for s,i,a,c in product(range(q),range(4),range(3),range(3)):
            loc=q+1+(((s*4+i)*3+a)*3+c)*(b+12)
            f=code[loc:loc+b];fixed=code[loc+b:loc+b+12]
            if s in mapping:
                assert int(f,2)==mapping[s] and f.count("1")==t
                rowfields+=1
            push(f,t if s in mapping else f.count("1"));push(fixed,fixed.count("1"))
        push("1",1);assert calc==out;prefixbits+=len(code)+1
        fields=[word(mapping[s],b) for s in mapping]
        chosen=[rng.choice(fields) for _ in range(30)]
        chosen=[f[::-1] for f in chosen];repack="".join(chosen)
        rep=counts(repack)
        for j,f in enumerate(chosen):
            assert rep[j*b:(j+1)*b+1]==[j*t+c for c in counts(f)]
        tables+=1
print("balanced native tables",tables,"variable fields",rowfields,"marked prefix positions",prefixbits,"independent pair bits",subpromise)
