"""Actual native five-tape witness validator, literal BINARY fuel.
Input/source work untouched by clock microsteps, no unary B prelude.
"""
from pathlib import Path
import sys
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'C2009_C2016/G2012'))
import outer as Q
N=Q.N;P=Q.P
from itertools import product

class BinaryWrapper:
    def __init__(self,E,B):
        assert isinstance(B,int) and B>=1
        self.E=E;self.B=B;self.L=B.bit_length()
        parsed=N.parse(E,2);self.parsed=parsed
        if parsed is None:self.q=1;return
        self.sq,self.srows=parsed
        self.dbase=self.L+3
        self.voff=self.dbase+3*self.sq
        self.vstates=N.verifier_states()
        self.vindex={v:i for i,v in enumerate(self.vstates)}
        self.q=self.voff+len(self.vstates)
    def dec(self,r):return self.dbase+3*r
    def row(self,z,a,w):
        if self.parsed is None:return N.Row(self.q+1,tuple(w)+(1,)*6)
        A,C,O,D,U=w
        writes=list(w);moves=[1]*5;im=1
        if z==0:
            # output left delimiter and binary fuel left delimiter
            writes[2]=writes[3]=2;moves[2]=moves[3]=2;dest=1
        elif 1<=z<=self.L:
            writes[3]=(self.B>>(z-1))&1;moves[3]=2;dest=z+1
        elif z==self.L+1:
            writes[3]=2;moves[3]=0;dest=z+1
        elif z==self.L+2:
            if D==2:moves[3]=2;dest=self.dec(0)
            else:moves[3]=0;dest=z
        elif self.dbase<=z<self.voff:
            rr,mode=divmod(z-self.dbase,3)
            if mode==0:
                # borrow before executing exactly one next source step.
                # Reaching high delimiter means original counter zero.
                if D==2:dest=self.q+1
                elif D==0:writes[3]=1;moves[3]=2;dest=z
                else:writes[3]=0;moves[3]=0;dest=z+1
            elif mode==1:
                if D==2:moves[3]=2;dest=z+1
                else:moves[3]=0;dest=z
            else:
                row=self.srows[N.scan_index(rr,a,(A,C))];x=row.actions
                writes[0],writes[1],im,moves[0],moves[1]=x[:5]
                if x[5]:writes[2]=x[5]-1;moves[2]=2
                dest=self.dec(row.dest) if row.dest<self.sq else (self.voff if row.dest==self.sq else self.q+1)
        else:
            target,im,ow,om=N.verify_step(self.vstates[z-self.voff],a,O)
            if ow is not None:writes[2]=ow
            moves[2]=om
            dest=self.q if target==N.YES else self.q+1 if target==N.NO else self.voff+self.vindex[target]
        return N.Row(dest,tuple(writes)+(im,)+tuple(moves))
    def table(self):
        return tuple(self.row(z,a,w) for z in range(self.q) for a,w in product(range(4),product(range(3),repeat=5)))
    def degree(self):return 4*self.L+20

def extract_out(rec):
    q,n,T=rec.q,rec.n,rec.t
    off=(q+2)*N.width(q)+T*(q+2+n+2+15*(T+1))+(q+2+n+2)+5*(T+1)+4*(T+1)
    a=[P.val(rec.trace[off+2*j:off+2*j+2]) for j in range(T+1)]
    if len(a)<2 or a[0]!=2:return Q.mark(())
    try:stop=a.index(2,1)
    except ValueError:return Q.mark(())
    if any(b not in (0,1) for b in a[1:stop]):return Q.mark(())
    return Q.mark(a[1:stop])

def run(E,B,F):
    W=BinaryWrapper(E,B);tab=W.table();E5=bytes(N.serialize(tab,W.q,5));ep=(W.q,tab)
    assert N.parse(E5,5)==ep
    M=N.Machine(F,5,W.q,lambda z,a,w:tab[N.scan_index(z,a,w)])
    rows=[P.snap(M)];steps=0
    while M.s<W.q:
        assert M.t<100*(W.L+1)*(B+1)+100*(len(F)+2)
        if W.dbase<=M.s<W.voff and (M.s-W.dbase)%3==2:steps+=1
        M.step();rows.append(P.snap(M))
    assert steps<=B and M.t<=(len(F)+2)**W.degree()
    r=P.build(E5,F,rows,W.degree(),())
    if r.yes:r.assignment=extract_out(r);assert Q.val(Q.mark(F),r.assignment)
    z=bytes(Q.packet(r));u=Q.mark((1,)*W.degree())
    assert Q.qcheck(E5,u,Q.mark(F),b'',z,ep)
    return W,E5,z,u,ep,steps,r

def source_trie(Fs):
    """Literal source trie emits actual supplied output before YES."""
    prefixes=sorted({F[:i] for F in Fs for i in range(len(F)+1)},key=lambda x:(len(x),x))
    ids={x:i+1 for i,x in enumerate(prefixes)}
    states={i:x for x,i in ids.items()}
    emit={};first={};n=1+len(prefixes)
    for F,w in Fs.items():
        if w:
            first[F]=n
            for i,b in enumerate(w):
                emit[n]=(n+1 if i+1<len(w) else None,b);n+=1
    q=n;rows=[]
    for s in range(q):
        for a in range(4):
            for w in product(range(3),repeat=2):
                output=0;im=1
                if s==0:dest=ids[()] if a==0 else q+1;im=2
                elif s in states:
                    p=states[s]
                    if a==3:
                        ans=Fs.get(p)
                        dest=q+1 if ans is None else (first[p] if ans else q)
                    elif a in (1,2):dest=ids.get(p+(a-1,),q+1);im=2
                    else:dest=q+1
                else:
                    d,b=emit[s];dest=q if d is None else d;output=b+1
                rows.append(N.Row(dest,tuple(w)+(im,1,1,output)))
    E=N.serialize(rows,q,2);assert N.parse(E,2)==(q,tuple(rows))
    return E
