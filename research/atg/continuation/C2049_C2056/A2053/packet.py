import sys,itertools
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C2017_C2024/D2018'));import transport as T
N=T.N;Q=T.Q;P=T.P
q=1;rows=tuple(N.Row(q,(1,2,1,2,1,2,2,0,2,0,2)) for _ in range(972));E=N.serialize(rows,q,5);u=Q.mark((1,));S,C,wire,up=T.prepare(E,u)
raw=N.encode_formula((((1,1),),));F=Q.mark(raw);w=Q.mark((0,1));fm,wp=T.query_map(S,F,w);K=tuple(Q.unmark(fm))
D=T.rawparse(K);assert D==(((0,1),(1,1)),((1,0),),((0,0),(0,1)))
canon=(((0,D[0][0][1]),),);assert T.spec(canon)[0]==D
z=T.forward(canon,(canon[0][0][1],));assert N.raw_verify(K,z)
M=N.Machine(K,5,q,lambda s,a,w:rows[N.scan_index(s,a,w)]);tr=[P.snap(M)];M.step();tr.append(P.snap(M))
old=Q.packet(P.build(E,K,tr,1,z));assert Q.qcheck(E,u,fm,wp,old)
new=T.transport(S,C,wire,up,E,u,F,w,old);assert new is not None and Q.qcheck(wire,up,F,w,new)
assert tuple(Q.unmark(Q.decode(wire,F,up,new,N.parse(wire,5)).assignment))==(0,1)
print('exact decoded normalized witness',len(z),'target packet',len(old),'old original packet',len(new),'degree',len(Q.unmark(up)),'original witness gap filled',flush=True)
