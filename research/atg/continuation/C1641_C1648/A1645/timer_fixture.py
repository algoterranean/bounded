"""Fresh original native binary timer; one unary mark per tick."""
from pathlib import Path
from itertools import product
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C1201'))
from native_wrapper1130 import Row,Machine,serialize,parse,scan_index,encode_formula

def compiler(H):
    L=H.bit_length()
    live=[('start',)]+[('write',j)for j in range(L)]+[('rightend',)]+[('rewind',j)for j in range(L)]+[('leftend',),('tick',)]
    live += [('dec',b,o)for b,o in product((0,1),repeat=2)]+[('back',o)for o in (0,1)]
    idx={s:i for i,s in enumerate(live)};q=len(live)
    def rule(i,a,w):
        s=live[i];tag=s[0];wr=list(w);moves=[1]*5
        if tag=='start':moves[4]=2;dest=('write',0)
        elif tag=='write':
            j=s[1];wr[4]=1+((H>>j)&1);moves[4]=2
            dest=('write',j+1)if j+1<L else ('rightend',)
        elif tag=='rightend':moves[4]=0;dest=('rewind',0)
        elif tag=='rewind':
            moves[4]=0;j=s[1];dest=('rewind',j+1)if j+1<L else ('leftend',)
        elif tag=='leftend':moves[4]=2;dest=('tick',)
        elif tag=='tick':
            wr[0]=1;moves[0]=2;dest=('dec',1,0)
        elif tag=='dec':
            b,o=s[1:];tr=w[4]
            if tr==0:moves[4]=0;dest=('back',o)
            else:
                old=tr-1;new=old^b;b=int(b and not old);o=int(o or new)
                wr[4]=new+1;moves[4]=2;dest=('dec',b,o)
        elif tag=='back':
            o=s[1]
            if w[4]==0:moves[4]=2;dest=('tick',)if o else q
            else:moves[4]=0;dest=s
        else:raise AssertionError
        return Row(dest if isinstance(dest,int) else idx[dest],tuple(wr+[1]+moves))
    return q,rule,L
F=encode_formula([[(0,True)]])
runs=marks=0
for b in range(1,7):
    H=1<<b;q,rule,L=compiler(H)
    m=Machine(F,5,q,rule)
    trace=[]
    while m.s<q:
        trace.append((m.s,m.head[0],m.head[4]));m.step()
    assert m.s==q
    expected=(2*L+3)*(H+1)
    assert m.t==expected and len(trace)==expected
    assert m.head[0]==H
    unary=tuple(m.tapes[0].get(i,0)for i in range(H))
    assert unary==(1,)*H and m.tapes[0].get(H,0)==0
    runs+=1;marks+=len(unary)
q,rule,L=compiler(4)
rows=tuple(rule(s,a,w)for s in range(q)for a in range(4)for w in product(range(3),repeat=5))
E=serialize(rows,q,5);assert parse(E,5)==(q,rows)
m=Machine(F,5,q,lambda s,a,w:rows[scan_index(s,a,w)])
assert m.run(1000)==q
assert tuple(m.tapes[0].get(i,0)for i in range(4))==(1,)*4
print('fresh binary timer runs',runs+1,'unary projected marks',marks+4,'serialized rows',len(rows))
