import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2017_C2024/D2018'));import transport as T
N=T.N;Q=T.Q;P=T.P
q=1;rows=tuple(N.Row(q+1,(1,1,1,1,1,1,1,1,1,1,1)) for _ in range(972));E=N.serialize(rows,q,5);u=Q.mark((1,))
S,C,wire,up=T.prepare(E,u)
F=N.encode_formula((((0,1),),));Fm=Q.mark(F);w=Q.mark(())
M=N.Machine(F,5,C.q,C.literal_row);pre=[P.snap(M)]
while C.states[M.s][0]!='read1':
 M.step();assert M.s<C.q;pre.append(P.snap(M))
tape0=dict(pre[-1][4][0]);tail=max(tape0)
K=tuple(tape0[i+1]-1 for i in range(2,tail-1,2));assert T.rawparse(K)==T.spec(T.rawparse(F))[0]
D=T.rawparse(K);assert len(D)==3 and D[0][0][0]==0
z=T.forward((((0,D[0][0][1]),),),(D[0][0][1],));assert N.raw_verify(K,z)
candidate=T.backward(T.rawparse(F),z);assert N.raw_verify(F,candidate)
fm,wp=T.query_map(S,Fm,w);assert tuple(Q.unmark(fm))==K
V=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);tr=[P.snap(V)];V.step();tr.append(P.snap(V))
old=Q.packet(P.build(E,K,tr,1,()));assert Q.qcheck(E,u,fm,wp,old)
new=T.transport(S,C,wire,up,E,u,Fm,w,old);assert new is not None and Q.qcheck(wire,up,Fm,w,new)
cert=Q.decode(wire,Fm,up,new,N.parse(wire,5));full=T.extract(cert,F)
assert tuple(full[:len(pre)])==tuple(z[1:] for z in pre)
assert not Q.qcheck(wire,up,Fm,Q.mark(candidate),new)
print('causal concrete pretarget prefix',len(pre)-1,'full original NO packet',len(new),'actual verified predicted return witness',candidate)
