from shift_wrapper import *
from itertools import product
import hashlib
# One fixed target that reads first 1, then differentiating following sign bit.
# It is just calibration, not globally sound SAT algorithm.
q=2;rr=[]
for s in range(q):
    for a,w in SCANS:
        if s==0:dest=q if a==3 else 1 if a==2 else 0
        else:dest=q if a==1 else q+1
        ac=(1,2,1,2,1,2,2,0,2,0,2) if s==0 else (2,1,2,1,2,1,0,2,0,2,0)
        rr.append(N.Row(dest,ac))
E=N.serialize(rr,q,5);ep=N.parse(E,5);u=Q.mark((1,))
C=Shift(E);wire=C.compile();new_ep=N.parse(wire,5);assert new_ep is not None
print('one literal wrapper states',C.q,'code bits',len(wire),'source bits',len(E),'SHA256',hashlib.sha256(wire).hexdigest(),flush=True)
# fixed exponents selected before instances; source d=1, d'=4d+12=16
up=Q.mark((1,)*16)
F1=Q.mark(N.encode_formula((((0,1),),)))
F0=Q.mark(N.encode_formula((((0,0),),((0,1),))))
Fe=Q.mark(())
orig=wrapped=0
for F,w in [(F1,(1,)),(F0,None),(Fe,())]:
    Kraw,v=shift(tuple(Q.unmark(F)));K=Q.mark(Kraw)
    old=snapshots(E,ep,K);yes=old[-1][1]==q
    assert yes==(w is not None)
    tw=forward(F,Q.mark(w)) if yes else None
    oldz=Q.packet(P.build(E,Kraw,old,len(Q.unmark(u)),Q.unmark(tw) if yes else None))
    oldrows,rec=decode_rows(E,K,u,oldz);assert oldrows==old
    new,cut=replay(C,F,oldrows,q)
    W=backward(F,K,rec.assignment) if yes else None
    newz=Q.packet(P.build(wire,Q.unmark(F),new,len(Q.unmark(up)),Q.unmark(W) if yes else None))
    assert Q.qcheck(wire,up,F,bytearray(),newz,new_ep)
    if yes:assert Q.qcheck(wire,up,F,Q.mark(w),newz,new_ep)
    else:
        for ww in ((0,),(1,),()):
            ch=Q.mark(ww);ch2=forward(F,ch)
            assert Q.val(F,ch)==Q.val(K,ch2)
            assert Q.qcheck(E,u,K,ch2,oldz) and Q.qcheck(wire,up,F,ch,newz,new_ep)
    orig+=len(oldz);wrapped+=len(newz)
    print('actual F/K bits',len(Q.unmark(F)),len(Kraw),'verdict',yes,'old/new elapsed',rec.t,len(new)-1,'cut',cut,'old/new packet bits',len(oldz),len(newz),flush=True)
# malformed marked raw direct physical NO.
F=Q.mark((0,));new,cut=replay(C,F,None,q)
newz=Q.packet(P.build(wire,Q.unmark(F),new,len(Q.unmark(up)),None))
assert Q.qcheck(wire,up,F,Q.mark(()),newz,new_ep)
wrapped+=len(newz)
print('malformed raw direct NO',len(new)-1,len(newz),'total old/new Q',orig,wrapped,flush=True)
# Independently actual Val equality and lift across varied CNFs including gaps/empty.
clauses=[(),((0,0),),((0,1),),((1,0),(3,1)),((3,0),(3,1))]
counts=[0,0,0]
for f0 in [()]+[(x,) for x in clauses]+[(x,y) for x in clauses for y in clauses]:
    F=Q.mark(N.encode_formula(f0));Kraw,width=shift(tuple(Q.unmark(F)));K=Q.mark(Kraw)
    assert len(Kraw)<=2*len(Q.unmark(F))
    for n in range(6):
        for w in product((0,1),repeat=n):
            fw=forward(F,Q.mark(w));assert Q.val(F,Q.mark(w))==Q.val(K,fw);counts[0]+=1
            if Q.val(K,Q.mark(w)):
                bw=backward(F,K,Q.mark(w));assert Q.val(F,bw);counts[1]+=1
    counts[2]+=1
print('validity reflections/lifts/formulas',counts)
