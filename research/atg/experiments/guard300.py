"""Finite D300 control: exact native guard movements and exact-width decoy positives."""
from itertools import product
from math import ceil
OPEN,CLOSE,POS,NEG,STROKE,END = '000','001','010','011','100','101'
def lit(i,b):return (POS if b else NEG)+STROKE*i+END
def taut(i):return OPEN+lit(i,1)+lit(i,0)+CLOSE
def verify(raw,out):
    ts=[raw[i:i+3] for i in range(0,len(raw),3)]; i=0; M=0
    while i<len(ts):
        assert ts[i]==OPEN; i+=1; sat=False
        while ts[i]!=CLOSE:
            sg=ts[i]; assert sg in (POS,NEG); i+=1; j=0
            while ts[i]==STROKE: j+=1; i+=1
            assert j and ts[i]==END; i+=1; M=max(M,j)
            sat |= j<=len(out) and int(out[j-1])==(sg==POS)
        assert sat; i+=1
    assert M==len(out)

def tag(seed,n,j,k):
    d=(k-1).bit_length()
    D=n-len(seed)-24-9*d
    i=next(i for i in range(3) if D>=24*i and (D-24*i)%9==0)
    z=(D-24*i)//9
    bits=format(j,f'0{d}b') if d else ''
    s=seed+OPEN+lit(1,1)+lit(1,0)+''.join(lit(1,int(a)) for a in bits)+lit(1,1)*z+CLOSE+taut(1)*i
    assert len(s)==n
    return s

def guard(raw):
    a='<'+raw+'>'
    h=0; state=('initial',); steps=0
    while True:
        steps+=1; scan=a[h]; delta=0
        if state==('initial',):
            assert scan=='<'
            delta=1; state=('read','')
        elif state[0]=='read':
            p=state[1]+scan
            if len(p)<6: delta=1;state=('read',p)
            elif p=='000010':delta=-1;state=('rewind',5)
            else:return 'reject',steps,h
        elif state[0]=='rewind':
            delta=-1
            k=state[1]-1
            if not k:
                h=max(0,min(h+delta,len(raw)+1))
                return 'dispatch',steps,h
            state=('rewind',k)
        h=max(0,min(h+delta,len(raw)+1))

count=0
positive=taut(1)
decoy=OPEN+lit(1,0)+lit(1,1)+CLOSE
for k in range(1,33):
    for extra in range(0,27,3):
        n=24+72+9*(k-1).bit_length()+extra
        words=set()
        for j in range(k):
            f=tag(decoy,n,j,k);words.add(f)
            verify(f,'0')
            assert guard(f)==('reject',7,6)
            p=tag(positive,n,j,k)
            verify(p,'0')
            assert guard(p)==('dispatch',12,0)
            assert 12<(n+2)**2
            count+=1
        assert len(words)==k
print('D300 paired exact-width guard controls:',count)
