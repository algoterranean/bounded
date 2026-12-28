from itertools import product
from random import Random
from native_wrapper1130 import Row, Machine, serialize, parse, scan_index

# Exact native two-work-tape search code demonstrating address subroutine.
# Input supplies a query address; it is first materialized on the scratch tape,
# then the native state tree looks up a hardwired ROM word without scanning ROM.
class ROM:
    def __init__(self,bits):
        assert bits and len(bits)&(len(bits)-1)==0
        self.bits=tuple(bits);self.L=len(bits).bit_length()-1
        self.states=[('start',),('load',),('rew',),('enter',)]
        self.states += [('node',i) for i in range(1,2*len(bits))]
        self.index={s:i for i,s in enumerate(self.states)};self.q=len(self.states)
    def row(self,s,a,w):
        y,q=w;write=y;im=1;wm=1;out=0
        st=self.states[s];kind=st[0]
        if kind=='start':
            write=2;wm=2;im=2;dest=('load',)
        elif kind=='load':
            if a in (1,2):
                write=a-1;wm=2;im=2;dest=st
            elif a==3:
                write=2;wm=0;dest=('rew',)
            else:dest='NO'
        elif kind=='rew':
            if y==2:dest=('enter',)
            else:wm=0;dest=st
        elif kind=='enter':
            wm=2;dest=('node',1)
        else:
            i=st[1]
            if i>=len(self.bits):
                if y!=2:dest='NO'
                else:out=1+self.bits[i-len(self.bits)];dest='YES'
            elif y in (0,1):
                wm=2;dest=('node',2*i+y)
            else:dest='NO'
        z=self.q if dest=='YES' else self.q+1 if dest=='NO' else self.index[dest]
        return Row(z,(write,q,im,wm,1,out))
    def rows(self):
        return tuple(self.row(s,a,w) for s in range(self.q) for a in range(4)
                     for w in product(range(3),repeat=2))

rng=Random(1166);checks=0;rows=0;serialized=0
for L in range(12):
    mem=[rng.getrandbits(1) for _ in range(1<<L)]
    rom=ROM(mem)
    assert rom.q==4+2*(1<<L)-1
    if L<=8:
        rs=rom.rows();E=serialize(rs,rom.q,2);q,parsed=parse(E,2)
        assert q==rom.q and rs==parsed
        tr=lambda s,a,w:parsed[scan_index(s,a,w)]
        serialized+=len(E);rows+=len(rs)
    else:tr=rom.row
    for j in range(len(mem)):
        addr=tuple((j>>i)&1 for i in range(L-1,-1,-1))
        machine=Machine(addr,2,rom.q,tr)
        assert machine.run(3*L+10)==rom.q
        assert machine.out==[mem[j]]
        assert machine.t==3*L+5
        checks+=3
    for bad in [tuple([0]*(L+1))]+([tuple([0]*(L-1))] if L else []):
        machine=Machine(bad,2,rom.q,tr)
        assert machine.run(4*L+20)==rom.q+1;checks+=1

# Locally accessible deterministic tensor transitions: one-hot row updates
# correspond exactly to following the unique nonzero entry.
tt=0
for W in range(1,25):
    for length in range(1,19):
        trans=[[[rng.randrange(W) for _ in range(W)] for b in range(2)] for i in range(length)]
        F=[rng.randrange(2) for _ in range(length)]
        v=[1]+[0]*(W-1);state=0
        for i,b in enumerate(F):
            mat=[[int(trans[i][b][x]==y) for y in range(W)] for x in range(W)]
            v=[sum(v[x]*mat[x][y] for x in range(W)) for y in range(W)]
            state=trans[i][b][state]
            assert v==[int(j==state) for j in range(W)]
            tt+=1

# Honest-index replay: one particular witness routine may cover infinitely many
# unary indexes without covering all codes; the index is not stored in the code.
replay=0
def g(m):return tuple(int(b) for b in bin(m*m+3)[2:])
def h(m):return (m*17)%29
def V(e,z):
    val=int(''.join(map(str,e)),2)
    return any((r*r+3==val and h(r)==z) for r in range(80))
def selector(e):
    for j in range((len(e)+2)**4+1):
        if g(j)==e and V(e,h(j)):return h(j)
for m in range(1,80):
    e=g(m)
    if m<=(len(e)+2)**4:
        assert V(e,selector(e));replay+=1

print('Native ROM execution controls:',checks)
print('Exact serialized transition rows:',rows,'bits:',serialized)
print('One-hot tensor transitions:',tt)
print('Length-honest replay controls:',replay)
print('Total controls excluding raw bits:',checks+rows+tt+replay)
