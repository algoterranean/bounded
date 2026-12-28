from pathlib import Path
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1553_C1560"/"D1553"/"factory.py"
sp=importlib.util.spec_from_file_location("a1589_native",P)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
enc,mark,verify=A.enc,A.mark,A.verify
TAUT=enc((((0,0),(0,1)),)); GOOD=mark((0,1)); BAD=()
modes=[
    ("fresh_after_no",False,False,False,True),
    ("upgrade_without_seed",False,False,True,True),
    ("upgrade_with_seed",False,True,True,True),
    ("valid_then_repeat_invalid",True,False,True,False),
    ("invalid_repeat_invalid",False,False,True,False),
    ("valid_fresh_invalid",True,False,False,False),
]
calls=matches=upgrades=passed=equal_reuse=0
for name,firstgood,provider,repeat,secondgood in modes:
    b0=int(firstgood or provider);b1=int(secondgood)
    # Payload includes the actual positive witness word only in provider mode.
    X=(TAUT,GOOD if provider else ())
    E,physical,(dec,b)=A.make(X,(b0,b1))
    assert dec==X
    first=A.F(0,dec[0])
    assert verify(first,GOOD)
    def source(i,prefix):
        if i==0:return first,GOOD if firstgood else BAD
        G=first if repeat else A.F(1,TAUT,(prefix[0][1]%2,E[-2]))
        return G,GOOD if secondgood else BAD
    def provide(F):
        return dec[1] if F==first and verify(F,dec[1]) else None
    def candidate(F,w):
        if verify(F,w):return w
        return provide(F)
    def fold(K,depth=0):
        global calls,matches
        calls+=1
        assert depth<=2
        pref=[];cache={}
        for i in range(2):
            F,w=source(i,pref)
            if F==K:return candidate(F,w) is not None
            if F not in cache:
                sig=fold(F,depth+1)
                phys,t=physical(F);matches+=1;assert sig==phys
                cand=candidate(F,w)
                assert (cand is not None)==sig
                cache[F]=(sig,t,cand)
            sig,t,cand=cache[F]
            if sig:assert cand is not None and verify(F,cand)
            elif verify(F,w):return False
            pref.append((sig,t,cand))
        return False
    pref=[];cache={};paircache={};stop=False
    for i in range(2):
        F,w=source(i,pref)
        if (F,w) in paircache:
            ans=paircache[F,w];equal_reuse+=1
        elif F in cache:ans=cache[F]
        else:
            sig=fold(F);phys,t=physical(F);matches+=1;assert sig==phys
            cand=candidate(F,w);assert sig==(cand is not None)
            ans=(sig,t,cand);cache[F]=ans
        sig,t,cand=ans
        if not sig and verify(F,w):
            assert F==first and i==1 and repeat and not b0
            upgrades+=1;stop=True;break
        assert (verify(F,cand) if sig else not verify(F,w))
        paircache[F,w]=ans;pref.append(ans);passed+=1
    assert stop==(name=="upgrade_without_seed")
print(dict(fresh_modes=len(modes),recursive_calls=calls,physical_comparisons=matches,passing_Q_guard_cases=passed,delayed_upgrade_stops=upgrades,exact_pair_reuses=equal_reuse))
