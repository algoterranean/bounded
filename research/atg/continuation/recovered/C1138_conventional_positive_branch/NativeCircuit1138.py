"""Explicit one-hot bounded native decision-machine circuit.
No degree field is used: the numerical horizon H comes from the
uniform bounded-record theorem. This finite executable supports
the external PV1 simulation argument, not a full object proof."""
from itertools import product
from native_wrapper1130 import SCAN_D,scan_index,move

class Circuit:
    def __init__(self,n):
        self.g=[('const',0),('const',1)]+[('in',i) for i in range(n)]
    def input(self,i):return i+2
    def NOT(self,x):
        if x<2:return 1-x
        self.g.append(('not',x));return len(self.g)-1
    def AND(self,*xs):
        if 0 in xs:return 0
        xs=tuple(x for x in xs if x!=1)
        if not xs:return 1
        a=xs[0]
        for b in xs[1:]:
            self.g.append(('and',a,b));a=len(self.g)-1
        return a
    def OR(self,*xs):
        if 1 in xs:return 1
        xs=tuple(x for x in xs if x!=0)
        if not xs:return 0
        a=xs[0]
        for b in xs[1:]:
            self.g.append(('or',a,b));a=len(self.g)-1
        return a
    def eval(self,a,outs):
        vals=[]
        for g in self.g:
            if g[0]=='const':v=g[1]
            elif g[0]=='in':v=a[g[1]]
            elif g[0]=='not':v=1-vals[g[1]]
            elif g[0]=='and':v=vals[g[1]]&vals[g[2]]
            else:v=vals[g[1]]|vals[g[2]]
            vals.append(v)
        return tuple(vals[i] for i in outs)

def compile_decision(rows,q,n,H):
    assert len(rows)==q*SCAN_D
    C=Circuit(n)
    state=[int(i==0) for i in range(q+2)]
    ip=[int(i==0) for i in range(n+2)]
    hp=[[int(i==0) for i in range(H+1)] for _ in range(5)]
    tapes=[[[1,0,0] for i in range(H+1)] for _ in range(5)]
    for step in range(H):
        ia=[ip[0],
            C.OR(*(C.AND(ip[j+1],C.NOT(C.input(j))) for j in range(n))),
            C.OR(*(C.AND(ip[j+1],C.input(j)) for j in range(n))),
            ip[-1]]
        wa=[[C.OR(*(C.AND(hp[k][j],tapes[k][j][v]) for j in range(H+1))) for v in range(3)] for k in range(5)]
        # All explicit state/scan matchers.
        active=[]
        for z in range(q):
            for a in range(4):
                for w in product(range(3),repeat=5):
                    wire=C.AND(state[z],ia[a],*(wa[k][w[k]] for k in range(5)))
                    active.append((wire,rows[scan_index(z,a,w)]))
        # Once terminal, pad the run by identities.
        terminal=C.OR(state[q],state[q+1])
        nxt=[C.OR(*(w for w,r in active if r.dest==z),state[z] if z>=q else 0) for z in range(q+2)]
        # Group row controls once; then move all heads concurrently.
        im=[C.OR(*(w for w,r in active if r.actions[5]==v),terminal if v==1 else 0) for v in range(3)]
        wm=[[C.OR(*(w for w,r in active if r.actions[6+k]==v),terminal if v==1 else 0) for v in range(3)] for k in range(5)]
        writes=[[C.OR(*(w for w,r in active if r.actions[k]==v)) for v in range(3)] for k in range(5)]
        ni=[C.OR(*(C.AND(ip[i],im[a]) for i in range(n+2) for a in range(3) if min(n+1,move(i,a))==j)) for j in range(n+2)]
        nh=[[C.OR(*(C.AND(hp[k][i],wm[k][a]) for i in range(H+1) for a in range(3) if min(H,move(i,a))==j)) for j in range(H+1)] for k in range(5)]
        nt=[]
        for k in range(5):
            row=[]
            for j in range(H+1):
                keep=C.OR(terminal,C.NOT(hp[k][j]))
                row.append([C.OR(C.AND(tapes[k][j][v],keep),C.AND(hp[k][j],writes[k][v])) for v in range(3)])
            nt.append(row)
        state,ip,hp,tapes=nxt,ni,nh,nt
    return C,state,ip,hp,tapes
