from pathlib import Path
from itertools import product
import random,sys
cont=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(cont/'C2009_C2016/G2012'))
import outer as Q
N,P=Q.N,Q.P
sys.path.insert(0,str(cont/'C1505_C1512/A1510'))
import closure2sat as raw

def enc(C): return tuple(raw.unmark(raw.encode(tuple(tuple(c) for c in C))))
def actual_w(F):
    Fm=Q.mark(F);C=raw.parse(Fm);assert C is not None
    return next((w for w in product((0,1),repeat=raw.width(C)) if Q.val(Fm,Q.mark(w))),None)

# States: initial left-marker state and actual trie prefixes. Add unreachable
# junk states to exercise extraction from large code and full one-hot history.
def compile_trie(Fs, junk=0):
    prefixes=sorted({F[:i] for F in Fs for i in range(len(F)+1)},key=lambda x:(len(x),x))
    ids={x:i+1 for i,x in enumerate(prefixes)}
    true={F for F,w in Fs.items() if w is not None}
    q=1+len(prefixes)+junk
    states={i:x for x,i in ids.items()}
    rows=[]
    for s in range(q):
      for a in range(4):
       for w in product(range(3),repeat=5):
        if s==0:
            dest=ids[()] if a==0 else q+1
        elif s in states:
            p=states[s]
            if a==3: dest=q if p in true else q+1
            elif a in (1,2): dest=ids.get(p+(a-1,),q+1)
            else: dest=q+1
        else: dest=s
        rows.append(N.Row(dest,tuple(w)+(2,)+(1,)*5))
    E=N.serialize(rows,q,5);assert N.parse(E,5)==(q,tuple(rows))
    return E,q,tuple(rows)

def run(F,q,rs):
    M=N.Machine(F,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
    history=[P.snap(M)]
    while M.s<q:
        M.step();history.append(P.snap(M));assert M.t<=len(F)+2
    return history

def extract(Fs, histories, q, rows):
    live=sorted({r[1] for hist in histories.values() for r in hist[:-1]})
    assert live[0]==0 and all(s<q for s in live)
    m=len(live); relabel={v:i for i,v in enumerate(live)}
    relabel[q]=m;relabel[q+1]=m+1
    seen={};checks=0
    for F,hh in histories.items():
      for pre,post in zip(hh,hh[1:]):
        t,s,h,H,C=pre
        a=N.read_input(F,h);w=tuple(dict(C[j]).get(H[j],0) for j in range(5))
        row=rows[N.scan_index(s,a,w)]
        newrow=N.Row(relabel[row.dest],row.actions)
        key=(relabel[s],a,w)
        assert key not in seen or seen[key]==newrow
        seen[key]=newrow;checks+=1
        assert P.step(pre,row,F)==post
    tab=tuple(seen.get((s,a,w),N.Row(m+1,tuple(w)+(1,)*6))
        for s in range(m) for a in range(4) for w in product(range(3),repeat=5))
    E2=N.serialize(tab,m,5);assert N.parse(E2,5)==(m,tab)
    for F,w in Fs.items():
       replay=run(F,m,tab)
       assert replay[-1][1]==m+(w is None)
       assert replay==[tuple([r[0],relabel[r[1]],*r[2:]]) for r in histories[F]]
       packet=Q.packet(P.build(E2,F,replay,1,w))
       assert Q.qcheck(E2,Q.mark((1,)),Q.mark(F),Q.mark(()),packet,(m,tab))
    return len(live),len(seen),checks

rng=random.Random(2279)
cases=[[],[[]],[[(0,1)]],[[(0,0)]],[[(0,0)],[(0,1)]],
       [[(0,1),(1,0)],[(0,0),(1,1)]]]
for _ in range(9):
    n=rng.randrange(1,4);cases.append([[(rng.randrange(n),rng.randrange(2)) for _ in range(rng.randrange(1,3))] for _ in range(rng.randrange(0,3))])
Fs={}
for C in cases:
    F=tuple(N.encode_formula(C));Fs[F]=actual_w(F)
E,q,rs=compile_trie(Fs,53)
H={F:run(F,q,rs) for F in Fs}
recordbits=0;challengechecks=0;yesno=[0,0]
for F,w in Fs.items():
    hh=H[F];assert len(hh)-1==len(F)+2
    z=Q.packet(P.build(E,F,hh,1,w));recordbits+=len(z)
    Fm=Q.mark(F);ep=(q,rs);u=Q.mark((1,))
    for x in (Q.mark(()),Q.mark((0,)),Q.mark((1,)),Q.mark((0,0)),Q.mark((1,1)),Q.mark(w or ())):
        expected=w is not None or not Q.val(Fm,x)
        assert Q.qcheck(E,u,Fm,x,z,ep)==expected
        challengechecks+=1
    assert Q.decode(E,Fm,u,z,ep).t==len(F)+2
    yesno[int(w is not None)]+=1
live,entries,checks=extract(Fs,H,q,rs)
print('actual historical raw inputs',len(Fs),'UNSAT/SAT',yesno,'native states',q,'live names',live,'observed rows',entries,'transition replays',checks,'full Q bits',recordbits,'Q challenge checks',challengechecks)
print('all exact trie, standard-degree one, live-name relabeling, and full native history controls passed')
