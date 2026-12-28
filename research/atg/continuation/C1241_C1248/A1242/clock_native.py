"""Reconstructed small physical instances of clock regularization.
Original pinned C1201 row serializer and simulator dependency lost; no fresh run claimed."""
from pathlib import Path
from itertools import product
import sys,random
sys.dont_write_bytecode=True
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
from native_wrapper1130 import Row,Machine,serialize,parse

def compiler(H,k):
    L=H.bit_length(); LOG=[(i,p) for i in range(k+1) for p in (0,1)]
    init=[('start',)]+[('write',j) for j in range(L)]+[('rightend',)]+[('rewind',j) for j in range(L)]+[('leftend',)]
    live=init+[('logical',s) for s in LOG]+[('dec',s,b,o) for s in LOG for b in (0,1) for o in (0,1)]+[('back',s,o) for s in LOG for o in (0,1)]
    ids={s:i for i,s in enumerate(live)};q=len(live)
    def rule(i,a,w):
        s=live[i];tag=s[0];writes=list(w);moves=[1]*5;im=1
        if tag=='start': moves[4]=2;dest=('write',0)
        elif tag=='write':
            j=s[1];writes[4]=1+((H>>j)&1);moves[4]=2
            dest=('write',j+1) if j+1<L else ('rightend',)
        elif tag=='rightend': moves[4]=0;dest=('rewind',0)
        elif tag=='rewind':
            moves[4]=0;j=s[1];dest=('rewind',j+1) if j+1<L else ('leftend',)
        elif tag=='leftend': moves[4]=2;dest=('logical',(k,0))
        elif tag=='logical':
            j,p=s[1]
            if j>0: p^=int(a==2);writes[0]=p+1;im=2;j-=1
            dest=('dec',(j,p),1,0)
        elif tag=='dec':
            l,b,o=s[1:];tr=w[4]
            if tr==0: moves[4]=0;dest=('back',l,o)
            else:
                old=tr-1;new=old^b;b=int(b and not old);o=int(o or new)
                writes[4]=new+1;moves[4]=2;dest=('dec',l,b,o)
        elif tag=='back':
            l,o=s[1:];tr=w[4]
            if tr==0:
                moves[4]=2;dest=('logical',l) if o else (q if l[0]==0 and l[1] else q+1)
            else: moves[4]=0;dest=s
        else: raise AssertionError
        return Row(dest if isinstance(dest,int) else ids[dest],tuple(writes+[im]+moves))
    return q,rule,L

def counter_pred(H,L,t):
    i,j=divmod(t,2*L+3)
    if i==H: return 1,[1]*L
    old=H-i;new=old-1;progress=min(L,max(0,j-1))
    bits=[1+(((new if z<progress else old)>>z)&1) for z in range(L)]
    if j<=1: head=1
    elif j<=L+1:head=j
    else:head=2*L+2-j
    return head,bits

if __name__=='__main__':
    R=random.Random(1242);checks=0;runs=0
    for H in (1,2,3,4,5,7,8,9,15,16,17,31):
      for _ in range(4):
        k=R.randrange(H+1);F=tuple(R.randrange(2) for _ in range(R.randrange(9)))
        q,rule,L=compiler(H,k);m=Machine(F,5,q,rule);pre=2*L+3;C=2*L+3
        for _ in range(pre):m.step()
        for t in range(H*C+1):
          head,bits=counter_pred(H,L,t);actual=[m.tapes[4].get(i,0) for i in range(1,L+1)]
          assert m.head[4]==head and actual==bits
          checks+=1
          if t<H*C: assert m.s<q;m.step()
        expected=sum(F[:max(k-1,0)])%2
        assert m.t==pre+H*C and m.s==(q if expected else q+1)
        if k>0: assert m.tapes[0][0]==expected+1
        runs+=1
    q,rule,L=compiler(3,2)
    rows=[rule(s,a,w) for s in range(q) for a in range(4) for w in product(range(3),repeat=5)]
    code=serialize(rows,q,5);p=parse(code,5);assert p and p[0]==q and p[1]==tuple(rows)
    from native_wrapper1130 import scan_index
    m=Machine((1,),5,q,lambda s,a,w:p[1][scan_index(s,a,w)])
    assert m.run(100)==q and m.t==(2*L+3)*4
    print(f'{runs} exact physical runs, {checks} random-access counter row controls, {len(rows)} serialized table rows replayed; all passed.')
