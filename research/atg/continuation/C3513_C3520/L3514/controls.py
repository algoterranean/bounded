"""Mathematical controls on the original integrated finite transition table."""
from pathlib import Path
from itertools import product
import sys,random
R=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(R/'C3329_C3336/A3329'))
import full
K=full.Full(); N=full.N; q=K.q
def sid(k):return K.ids[('fb',(k,))]
consume,carry,checkwidth,newmarker,toright=sid('consume_start'),sid('carry'),sid('checkwidth'),sid('newmarker'),sid('toright')
status=K.ids[('fb_status',)]
test={s for s,st in enumerate(K.states) if st[0]=='fb' and st[1][0] in ('consume_start','consume','capback','verify','rewleft')}
# Exhaust all literal table rows for verifier echo and width-quiet
# source states; state membership closure is a finite control here.
count=0
for s in test|{carry,toright,checkwidth,newmarker,status}:
    for a,w in product(range(4),product(range(3),repeat=5)):
        row=K.row(s,a,w); t=w[2]; d=w[3]
        if s in test:
            assert row.dest in test|{carry,q,status}
            assert row.actions[2]==(2 if K.states[s][1]==("verify",("seal",)) else t)
            assert row.actions[3]==d and row.actions[9]==1
        if s==carry and t in (0,1) or s==toright or s in (checkwidth,newmarker):
            assert row.actions[3]==d and row.actions[9]==1
        if s==checkwidth and t==2 and d==2:
            assert row.dest==status and row.actions[0]==1 and row.actions[6]==1
        if s==status and w[0]==1:
            assert row.dest==q+1
        count+=1
print('literal verifier and candidate control row certificates',count,len(test),'test states',flush=True)
def cand(w):return {0:2,**{j+1:x for j,x in enumerate(w)},len(w)+1:2}
def payload(M,w):return tuple(M.tapes[2].get(j+1,0) for j in range(w))
def assert_tail(M,w):
    assert all(v==0 for p,v in M.tapes[2].items() if p>w+1)
rng=random.Random(3514); tests=steps=yes=0
for _ in range(500):
    # mix actual formula grammar and arbitrary raw strings
    F=tuple(rng.randrange(2) for _ in range(rng.randrange(17))) if _%2 else N.encode_formula(
        [[(rng.randrange(5),rng.randrange(2)) for j in range(rng.randrange(4))] for i in range(rng.randrange(5))])
    n=len(F); w=rng.randrange(min(n,8)+1); a=tuple(rng.randrange(2) for j in range(w))
    M=N.Machine(F,5,q,K.row); M.s=consume; M.h=n+1; M.head[2]=w+1; M.head[3]=w
    M.tapes[2]=cand(a); W={0:2,**{j:1 for j in range(1,n+1)},n+1:2}; M.tapes[3]=W.copy()
    M.tapes[4]={0:2,1:1,2:2}; M.head[4]=2
    while M.s not in (carry,q,status):
        assert M.s in test and M.head[3]==w and M.tapes[3]==W
        assert M.tapes[2]==cand(a); assert_tail(M,w)
        assert M.t<20*(n+w+10)
        M.step()
    assert M.head[3]==w and M.tapes[3]==W and M.tapes[2]==cand(a)
    assert (M.s==q)==N.raw_verify(F,a)
    tests+=1;steps+=M.t;yes+=M.s==q
print('actual full single-test width and candidate invariants',tests,yes,'YES',steps,'rows',flush=True)
# Full variable-width enumeration of all raw strings of length <=6.
# Paid candidate cap exactly 2^(n+1)-1; physical status1 must reach
# global NO only after every candidate has been tested.
cases=rows=accepted=negative=totalchecks=0
for n in range(7):
    for F in product(range(2),repeat=n):
        cap=(1<<(n+1))-1
        M=N.Machine(F,5,q,K.row);M.s=sid('start');M.h=0
        M.tapes[4]={0:2,**{j:1 for j in range(1,cap+1)},cap+1:2};M.head[4]=cap+1
        marked=[]
        while M.s not in (q,q+1):
            if M.s==consume:
                w=M.head[3]
                assert M.tapes[3]=={0:2,**{j:1 for j in range(1,n+1)},n+1:2}
                assert M.head[2]==w+1
                a=payload(M,w)
                assert all(x in (0,1) for x in a)
                assert M.tapes[2][0]==2 and M.tapes[2][w+1]==2
                assert_tail(M,w)
                x=(1<<w)+sum(v<<j for j,v in enumerate(a));marked.append(x)
                assert x==len(marked)
            if M.s==status:
                assert M.tapes[0].get(0,0)==1
                assert len(marked)==cap
            assert M.t<100_000
            M.step()
        sat=any(N.raw_verify(F,tuple((x>>j)&1 for j in range(x.bit_length()-1))) for x in marked)
        assert (M.s==q)==sat
        if M.s==q:
            accepted+=1
            assert not any(N.raw_verify(F,tuple((x>>j)&1 for j in range(x.bit_length()-1))) for x in marked[:-1])
        else:
            negative+=1;assert len(marked)==cap
        cases+=1; rows+=M.t; totalchecks+=len(marked)
print('actual whole fallback enumeration',cases,'cases',accepted,'YES',negative,'NO',totalchecks,'checked candidates',rows,'rows')
