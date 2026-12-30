"""Finite actual two-round source/entropy controls, NOT cryptographic experiments."""
import sys, math, random
from pathlib import Path
from collections import Counter
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/"C2721_C2728"/"D2722"))
from controls import first_reply,decode_key,compile_keyed,table_from_packed,physical,validate
N,G,M=32,256,8192
Q=(M-1).bit_length()
def main():
    keys=list(range(32)); outputs={}; codes={}; first={}; checks=0
    for k in keys:
        c=first_reply(N,G,k)
        assert validate(N,G,c) and table_from_packed(N,G,c,M)==0
        assert decode_key(N,G,c)==k
        kc,_=compile_keyed(N,G,decode_key(N,G,c),Q)
        assert validate(N,G,kc)
        y=table_from_packed(N,G,kc,M)
        for j in [0,1,17,127,1023,M-1]:
            assert physical(N,G,c,j)==0
            assert physical(N,G,kc,j)==((y>>j)&1)
            checks+=2
        first[k]=c; outputs[k]=y; codes[k]=kc
    # Candidate decoder only sees target and sketch. For this toy it returns
    # a known deterministic code based on sketch; the exact target check
    # may pass unexpectedly because toy-key collisions are allowed.
    comparisons=0; heavychecks=0
    for b in range(6):
        mask=(1<<b)-1
        sk={k:decode_key(N,G,first[k])&mask for k in keys}
        reps={a:codes[a] for a in set(sk.values())}
        imgs={a:table_from_packed(N,G,c,M) for a,c in reps.items()}
        good={k for k in keys if imgs[sk[k]]==outputs[k]}
        counts=Counter(sk.values())
        e=len(good)/len(keys)
        H=sum((c/len(keys))*math.log2(len(keys)/c) for c in counts.values())
        paired=0; matched=0
        for k in keys:
            for j in keys:
                acc=imgs[sk[j]]==outputs[k]
                match=k in good and sk[k]==sk[j]
                assert not match or acc
                paired+=acc; matched+=match
                comparisons+=1
        exact=sum(counts[sk[k]] for k in good)
        assert matched==exact
        assert paired/len(keys)**2+1e-12 >= (e*2**(-H/e) if e else 0)
        for q in range(1,len(keys)+1):
            heavy=sum(counts[sk[k]]>=q for k in good)
            assert paired>=heavy*q;heavychecks+=1
        print(f"b={b}, H={H:.3f}, good={len(good)}, accepted pairs={paired}, matched-good pairs={matched}")
    # Nonuniform sketch probabilities, not merely number of output symbols.
    sk={k:0 if k<24 else 1+(k&3) for k in keys}
    # Decoder class zero represents key0; use first representative for other.
    reps={}
    for k,a in sk.items(): reps.setdefault(a,outputs[k])
    good={k for k in keys if reps[sk[k]]==outputs[k]}
    cnt=Counter(sk.values()); H=sum((c/32)*math.log2(32/c) for c in cnt.values())
    eps=len(good)/32
    exact=sum(cnt[sk[k]] for k in good)
    assert exact/1024+1e-12>=eps*2**(-H/eps)
    for q in range(1,33):
        assert sum(cnt[sk[k]]>=q for k in good)*q<=exact;heavychecks+=1
    print("nonuniform fibers",dict(cnt),f"H={H:.6f}, good={len(good)}, matched-good pairs={exact}")
    print(f"PASS {len(keys)*2} actual full literal prefix tables ({len(keys)*2*M} bit rows), {checks} scalar checks, {comparisons} pair checks, {heavychecks} heavy threshold checks.")
    # Actual high-zero restriction for non-power-of-two physical N,
    # with malformed/future parent fields deliberately included.
    from compiler import DAG
    rng=random.Random(2730); rest=0; samples=0
    for n,L in [(17,2),(19,2),(19,3),(21,2)]:
        g=n; m=n**L; ell=m.bit_length()-1
        assert m<=1<<n and ell<=n
        w=(n+g).bit_length(); mask=(1<<w)-1
        for _ in range(5):
            rows=[(rng.randrange(1<<w),rng.randrange(1<<w)) for j in range(g)]
            c=sum(a<<(2*w*j)+0 for j,(a,b) in enumerate(rows)) + sum(b<<(w*(2*j+1)) for j,(a,b) in enumerate(rows))
            d=DAG(ell);zero,_=d.consts()
            for j,(a,b) in enumerate(rows):
                def tr(r):return r if r<ell else ell+3+(r-n) if n<=r<n+j else zero
                d.nand(tr(a),tr(b))
            rc=d.pack(g+3)
            original=table_from_packed(n,g,c,1<<ell)
            assert validate(ell,g+3,rc) and original==table_from_packed(ell,g+3,rc,1<<ell)
            rest+=1<<ell
            for j in [0,(1<<ell)-1, rng.randrange(1<<ell)]:
                assert physical(n,g,c,j)==physical(ell,g+3,rc,j)
                samples+=1
    print(f"Non-power-of-two arbitrary packed source restriction: {rest} full low-assignment rows, {samples} scalar comparisons; actual reduced budget G+3.")
if __name__=="__main__":main()
