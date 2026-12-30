"""Physical κ→arbitrary represented five-tape target composition fixture."""
from wrapper import *
import hashlib
P,pq=compile_actual()
E,q,rows=build_target(1) # genuine 5-tape machine traverses K to right wall, NO
C=CanonPipeline(P,pq,E);wire=C.compile()
print('literal wrapper states',C.q,'serialized bits',len(wire),'SHA256',hashlib.sha256(wire).hexdigest(),flush=True)
# Independent entire literal parser checks canonical row-table format.
parsed=N.parse(wire,5);assert parsed is not None and parsed[0]==C.q
for s in range(C.q):
    for a,w in (SCANS[0],SCANS[-1]):
        z=parsed[1][N.scan_index(s,a,w)]; y=C.literal_row(s,a,w); assert (z.dest,z.actions)==(y.dest,y.actions)
for i,cn in enumerate(((),(((0,1),),),(((1,0),(0,1)),((1,0),(0,1)),((4,1),(4,0))), ((),((2,1),),((2,1),)))):
    F=N.encode_formula(cn);K,_=spec(cn)
    t,m,cut,hist,old=replay_wrapper(C,F,K,q,rows,keep=(i==0))
    print('physical wrapper case',i,'F/K bits',len(F),len(K),'target steps',t,'physical steps',m,'phase cutoff',cut,'exact checkpoints',len(old),flush=True)
    if i==0:
        import packed_q as Q
        d=1
        oldhist=[(j,*z) for j,z in enumerate(old)]
        target=Q.build(E,K,oldhist,d,None)
        assert Q.check_q(E,Q.mark(K),Q.mark((1,)*d),bytearray(),target)
        dp=18
        new=Q.build(wire,F,hist,dp,None)
        assert Q.check_q(wire,Q.mark(F),Q.mark((1,)*dp),bytearray(),new,parsed=parsed)
        print('actual historical old and wrapper Q both pass, degree',d,'->',dp,'target trace bits',len(target.trace),'wrapper trace bits',len(new.trace),'clock bits',len(new.clock),flush=True)
