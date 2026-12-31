"""Actual serialized O first-clause rejection paths for empty candidate."""
from pathlib import Path
from itertools import product
import runpy
old=Path(__file__).resolve().parents[2]/'C3361_C3368/L3362/controls.py'
env=runpy.run_path(str(old));K=env['K'];N=env['N'];raw=env['raw'];b=env['b'];q=env['q']
sc=env['sc'];rowaddr=env['rowaddr'];actaddr=env['actaddr'];val=env['val']
paths=[]
paths.append(('emptyClause',[0, 0, 0, 0, 0, 1],[(20, 1, 23, 1, 2, 0, 0), (23, 1, 29, 1, 2, 0, 0), (29, 1, 36, 1, 2, 0, 0), (36, 1, 38, 1, 2, 0, 0), (38, 1, 43, 1, 2, 0, 0), (43, 2, 22, 2, 1, 0, 1)]))
paths.append(('literal00',[0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0],[(20, 1, 23, 1, 2, 0, 0), (23, 1, 29, 1, 2, 0, 0), (29, 1, 36, 1, 2, 0, 0), (36, 1, 38, 1, 2, 0, 0), (38, 2, 44, 1, 2, 0, 0), (44, 1, 52, 1, 2, 0, 0), (52, 2, 57, 1, 2, 0, 0), (57, 1, 64, 1, 2, 0, 0), (64, 1, 72, 2, 2, 0, 1), (72, 2, 77, 1, 2, 1, 1), (77, 1, 84, 1, 2, 1, 1), (84, 1, 33, 0, 1, 1, 0)]))
paths.append(('literal01',[0, 0, 0, 0, 1, 0, 1, 0, 0, 1, 0, 1],[(20, 1, 23, 1, 2, 0, 0), (23, 1, 29, 1, 2, 0, 0), (29, 1, 36, 1, 2, 0, 0), (36, 1, 38, 1, 2, 0, 0), (38, 2, 44, 1, 2, 0, 0), (44, 1, 52, 1, 2, 0, 0), (52, 2, 57, 1, 2, 0, 0), (57, 1, 64, 1, 2, 0, 0), (64, 1, 72, 2, 2, 0, 1), (72, 2, 77, 1, 2, 1, 1), (77, 1, 84, 1, 2, 1, 1), (84, 2, 33, 0, 1, 1, 0)]))
paths.append(('literal10',[0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0],[(20, 1, 23, 1, 2, 0, 0), (23, 1, 29, 1, 2, 0, 0), (29, 1, 36, 1, 2, 0, 0), (36, 1, 38, 1, 2, 0, 0), (38, 2, 44, 1, 2, 0, 0), (44, 2, 53, 1, 2, 0, 0), (53, 2, 59, 1, 2, 0, 0), (59, 1, 68, 1, 2, 0, 0), (68, 1, 73, 2, 2, 0, 1), (73, 2, 79, 1, 2, 1, 1), (79, 1, 88, 1, 2, 1, 1), (88, 1, 33, 0, 1, 1, 0)]))
paths.append(('literal11',[0, 0, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1],[(20, 1, 23, 1, 2, 0, 0), (23, 1, 29, 1, 2, 0, 0), (29, 1, 36, 1, 2, 0, 0), (36, 1, 38, 1, 2, 0, 0), (38, 2, 44, 1, 2, 0, 0), (44, 2, 53, 1, 2, 0, 0), (53, 2, 59, 1, 2, 0, 0), (59, 1, 68, 1, 2, 0, 0), (68, 1, 73, 2, 2, 0, 1), (73, 2, 79, 1, 2, 1, 1), (79, 1, 88, 1, 2, 1, 1), (88, 2, 33, 0, 1, 1, 0)]))

checks=0
for name,bits,rows in paths:
    for s,a,d,mv,im,h,hh in rows:
        for w0,w1,w3,w4 in product(range(3),repeat=4):
            r=sc(s,a,(w0,w1,2,w3,w4))
            assert val(raw[rowaddr(r):rowaddr(r)+b])==d
            assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[2,mv,im]
            checks+=1
print('actual serialized first-clause paths',len(paths),'row certificates',checks,flush=True)
cases=steps=0
for clauses in ([[]],[[],[(0,1)]],*[ [[(var,sign)]] for var in range(18) for sign in (0,1)],*[ [[(var,sign),(var+1,1-sign)], []] for var in range(18) for sign in(0,1)]):
    F=N.encode_formula(clauses)
    hits=[(name,bits,rows)for name,bits,rows in paths if list(F[:len(bits)])==bits]
    assert len(hits)==1,(F,hits)
    name,bits,rows=hits[0]
    M=N.Machine(F,5,q,K.row)
    start=3*len(F)+13
    for _ in range(start):M.step()
    assert (M.s,M.h,M.head[2],M.tapes[2])==(20,1,0,{0:2,1:2})
    for s,a,d,mv,im,h,hh in rows:
        assert M.s==s and M.head[2]==h and N.read_input(F,M.h)==a
        M.step();assert M.s==d and M.head[2]==hh and M.tapes[2]=={0:2,1:2}
        steps+=1
    assert M.h==len(bits) and M.t==start+len(bits)
    assert K.states[M.s] in (('fb',('rewleft',)),('fb',('carry',)))
    cases+=1
print('actual first-clause rejection fixtures',cases,'post-entry physical steps',steps,flush=True)
checks=0
for s,d,mv in ((33,22,2),(22,28,1)):
    for a,w0,w1,w3,w4 in product(range(4),range(3),range(3),range(3),range(3)):
        r=sc(s,a,(w0,w1,2,w3,w4))
        assert val(raw[rowaddr(r):rowaddr(r)+b])==d
        assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(2,8,5)]==[2,mv,1]
        if s==22:
            assert [val(raw[actaddr(r,j):actaddr(r,j)+2])for j in(3,9)]==[w3,2]
        checks+=1
print('actual serialized rejected-empty carry and width entry rows',checks,flush=True)
cases=steps=0
for clauses in ([[]],[[],[(0,1)]],*[ [[(var,sign)]] for var in range(18) for sign in (0,1)]):
    F=N.encode_formula(clauses)
    M=N.Machine(F,5,q,K.row)
    start=3*len(F)+13
    for _ in range(start):M.step()
    while M.s!=28:
        M.step()
        assert M.t<=start+14
    assert M.t==start+(7 if not clauses[0] else 14)
    assert M.head[2]==1 and M.tapes[2]=={0:2,1:2}
    assert M.head[3]==1 and M.tapes[3].get(1,0)==1
    assert M.head[4]==2 and M.tapes[4].get(1,0)==0
    cases+=1;steps+=M.t-start
print('actual carry rejoin and checked-width fixtures',cases,'post-entry steps',steps,flush=True)
