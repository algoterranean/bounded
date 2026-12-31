"""Exercise actual witness.local round/metaback/count rows and generic frame.
No core SAT semantics; validates the unchanged query payload under consumption.
"""
from pathlib import Path
import sys
from itertools import product
sys.path.insert(0,str(Path(__file__).resolve().parents[2]/'C3337_C3344'/'A3337'))
from witness import local,YES
cases=rows=preserved=0
for mx in range(13):
    for r in range(mx+1):
        for n in range(5):
            for F in product(range(2),repeat=n):
                a=[0]*64;b=[0]*64
                b[:mx+n+3]=[2]+[0]*r+[1]*(mx-r)+[2]+list(F)+[2]
                old=b[mx+1:mx+n+3]
                h0=0;h1=mx+1;state=('round',)
                def advance():
                    global h0,h1,state,rows
                    d,act=local(state,3,a[h0],b[h1])
                    sa,sb,im,m0,m1,out=act
                    assert im==1 and out==0
                    a[h0]=sa;b[h1]=sb
                    h0=max(0,h0+m0-1);h1=max(0,h1+m1-1)
                    state=d;rows+=1
                    assert b[mx+1:mx+n+3]==old
                advance()
                assert state==('metaback',) and h0==1 and h1==mx
                assert a==[2]+[0]*63
                while state==('metaback',):advance()
                assert state==('count',) and h0==1 and h1==1
                for c in range(r):
                    assert state==('count',)
                    assert a==[2]+[1]*c+[0]*(63-c)
                    assert b[1:mx+1]==[0]*r+[1]*(mx-r)
                    advance()
                advance()
                if r<mx:
                    assert state==('toquery',)
                    assert h0==r+2 and h1==r+2
                    assert a==[2]+[1]*(r+1)+[0]*(62-r)
                    assert b[1:mx+1]==[0]*(r+1)+[1]*(mx-r-1)
                else:
                    assert state==YES
                    assert a==[2]+[1]*r+[0]*(63-r)
                cases+=1;preserved+=len(old)
print(f'actual local phase cases {cases}; native transitions {rows}; unchanged query payload/marker cells {preserved}')
