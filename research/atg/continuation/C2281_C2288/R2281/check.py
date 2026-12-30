from pathlib import Path
from itertools import product
import sys
C=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(C/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
q=64;live_limit=q-1;k=3;u=Q.mark((1,))
# Three independently writable low bits of action[0] on distinct scan
# rows in one unreachable spare state. All other row fields fixed/legal.
R=N.width(q)+22
spare_rows=[N.scan_index(q-1,0,(0,0,0,0,i)) for i in range(3)]
spare=[q+1+r*R+N.width(q)+1 for r in spare_rows]
Fpos=tuple(N.encode_formula([[(0,1)]]));Fneg=tuple(N.encode_formula([[(0,0)]]))
Fbad=tuple(N.encode_formula([[(0,1)],[(0,0)]]))
W={Fpos:(1,),Fneg:(0,)}
def make(rows):
    # Stable prefix state allocation in order of first occurrence.
    ids={():1};terminal={}
    for F,w in rows:
        if F in terminal:
            assert terminal[F]==w;continue
        for i in range(1,len(F)+1):
            p=F[:i]
            if p not in ids:
                assert len(ids)+1<live_limit
                ids[p]=len(ids)+1
        terminal[F]=w
    states={v:p for p,v in ids.items()};rs=[]
    for s in range(q):
        for a in range(4):
            for w in product(range(3),repeat=5):
                if s==0:dest=1 if a==0 else q+1
                elif s in states:
                    p=states[s]
                    dest=(q if terminal.get(p) is not None else q+1) if a==3 else ids.get(p+(a-1,),q+1) if a in (1,2) else q+1
                else:dest=s
                rs.append(N.Row(dest,tuple(w)+(2,)+(1,)*5))
    for r in spare_rows:
        old=rs[r];rs[r]=N.Row(old.dest,(0,)+old.actions[1:])
    E=bytearray(N.serialize(rs,q,5));assert all(E[i]==0 for i in spare)
    return E,rs,ids
def observe(E,L):
    return sum(E[i] for i in L)%2
def compile(rows,views):
    E,rs,ids=make(rows)
    # Solve all actual stacked views at once (3-bit brute force diagnostic;
    # Gaussian elimination works in polynomial time in the general proof).
    sol=next((z for z in product((0,1),repeat=k) if all((observe(E,L)+sum(z[i] for i in range(k) if spare[i] in L))%2==v for L,v in views)),None)
    assert sol is not None
    for i,z in enumerate(sol):
        E[spare[i]]=z;old=rs[spare_rows[i]]
        rs[spare_rows[i]]=N.Row(old.dest,(z,)+old.actions[1:])
    assert tuple(E)==N.serialize(rs,q,5)
    assert N.parse(E,5)==(q,tuple(rs))
    assert all(observe(E,L)==v for L,v in views)
    return E,tuple(rs),ids
def packet(F,w,E,rs):
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)]);H=[P.snap(M)]
    while M.s<q:
        M.step();H.append(P.snap(M));assert M.t<=len(F)+2
    assert H[-1][1]==q+(w is None)
    z=Q.packet(P.build(E,F,H,1,w))
    assert Q.qcheck(E,u,Q.mark(F),b'',z,(q,rs))
    return bytes(z)
def sigview(i,old_packets):
    # Actual selected live code positions may depend on earlier *full*
    # records. The spare coefficient rows form a triangular invertible map.
    tag=sum(sum(z[::max(1,len(z)//17)]) for z in old_packets)%N.width(q)
    live=[q+1+(N.scan_index(1,3,(0,)*5))*R+tag,
          q+1+(N.scan_index(min(2+i,live_limit-1),1+i%2,(0,)*5))*R+tag]
    # Include terminal low destination bit of first live prefix state; it
    # eventually changes under NO->YES, and is observed on stage0 as well.
    first_end=q+1+N.scan_index(1+len(Fpos),3,(0,)*5)*R+N.width(q)-1
    return tuple(sorted(set(live+[first_end,spare[i]]+([spare[i-1]] if i else []))))
def gen(i,entries,packets,sig):
    if i==0:return Fpos if sig==0 else Fneg
    if i==1:
        earlier_yes=bool(Q.fields(packets[0])[1][0])
        if not earlier_yes:return Fbad
        # actual full earlier packet can be inspected; branch uses sig and sign
        return Fneg if entries[0][0]==Fpos else Fpos
    if not Q.fields(packets[0])[1][0]:return entries[0][0]
    if not Q.fields(packets[1])[1][0]:return entries[1][0]
    return Fbad
def packet_all(entries,E,rs):
    return [packet(F,w,E,rs) for F,w in entries]
def extend(entries,views,committed):
    # all retained stages' full packets remain byte-identical after every
    # append or spare-mask change.
    global stable,checks
    while len(entries)<k:
        i=len(entries);E,rs,_=compile(entries,views)
        pp=packet_all(entries,E,rs)
        assert pp==committed
        L=sigview(i,pp);v=observe(E,L)
        F=gen(i,entries,pp,v)
        views.append((L,v))
        w=next((w for FF,w in entries if FF==F),None)
        entries.append((F,w))
        E2,rs2,_=compile(entries,views)
        pp2=packet_all(entries,E2,rs2)
        assert pp2[:-1]==committed
        stable+=len(committed);checks+=1
        committed=pp2
    return entries,views,committed
def choices(entries,E,packets):
    # Actual extractor may inspect FINAL code and full records; in this
    # controlled finite family its chosen challenge is literal valid witness
    # for the last queried key if it is SAT.
    assert all(E[i] in (0,1) for i in spare)
    assert len(Q.fields(packets[-1]))==5
    return [b'',b'',Q.mark(W[entries[-1][0]]) if entries[-1][0] in W else b'']
stable=0;checks=0;promotions=0;challengechecks=0;seen=[];packetbits=0
entries,views,committed=extend([],[],[])
while True:
    E,rs,ids=compile(entries,views);pp=packet_all(entries,E,rs)
    assert pp==committed
    sign=sum((w is not None)<<(k-1-i) for i,(F,w) in enumerate(entries))
    assert not seen or sign>seen[-1]
    seen.append(sign);cc=choices(entries,E,pp)
    bad=[min(i for i,(G,_) in enumerate(entries) if G==F)
         for (F,w),c in zip(entries,cc) if w is None and Q.val(Q.mark(F),c)]
    if not bad:
        for (F,w),c,z in zip(entries,cc,pp):
            assert Q.qcheck(E,u,Q.mark(F),c,z,(q,rs));challengechecks+=1
        packetbits+=sum(map(len,pp));break
    j=min(bad);F=entries[j][0]
    actual=next(c for (G,w),c in zip(entries,cc) if G==F and Q.val(Q.mark(G),c))
    oldp=pp[:j];oldv=views[:j+1]
    # keep original query's own signature, even when its response changes
    new=entries[:j]+[(F,tuple(Q.unmark(actual)))]
    E1,r1,_=compile(new,oldv);p1=packet_all(new,E1,r1)
    assert oldp==p1[:j] and gen(j,new[:j],p1[:j],oldv[j][1])==F
    stable+=j;promotions+=1
    entries,views,committed=extend(new,list(oldv),p1)
assert len(set(seen))==len(seen) and len(seen)<=2**k
print('actual masked trie promotions',promotions,'lex codes',seen,'append checks',checks,'unchanged full packet prefix checks',stable,'final Q challenge checks',challengechecks,'final packet bits',packetbits,'fixed q',q)
# Direct code read of promoted terminal bit has no compensating spare
# image. Exact target cannot be preserved despite valid genuine native code.
E0,r0,id0=compile([(Fpos,None)],[])
E1,r1,id1=compile([(Fpos,(1,))],[])
assert id0==id1
idx=q+1+N.scan_index(id0[Fpos],3,(0,)*5)*R+N.width(q)-1
assert E0[idx]!=E1[idx]
assert idx not in spare
print('actual unmasked terminal observation flips',E0[idx],E1[idx],'spare image zero',True)
