from itertools import product
from random import Random
rng=Random(1661)
class Proof:
    def __init__(self):self.cs=[];self.axioms=[];self.steps=0;self.next=1
    def var(self):v=self.next;self.next+=1;return v
    def ax(self,*c):
        self.cs.append(frozenset(c));self.axioms.append(frozenset(c));return len(self.cs)-1
    def res(self,i,j,p):
        a,b=self.cs[i],self.cs[j]
        assert p in a and -p in b
        c=(a-{p})|(b-{-p})
        self.cs.append(c);self.steps+=1
        return len(self.cs)-1
    def and_(self,a,b):
        g=self.var()
        return g,(self.ax(-g,a),self.ax(-g,b),self.ax(g,-a,-b))
    def not_(self,a):
        g=self.var()
        return g,(self.ax(-g,-a),self.ax(g,a))
    def xnor(self,a,b):
        e=self.var()
        return e,(self.ax(a,b,e),self.ax(a,-b,-e),self.ax(-a,b,-e),self.ax(-a,-b,e))
    def bit_eq_from_unit(self,gates,unit,e):
        # equivalences (-a,b), (a,-b)
        return self.res(unit,gates[2],e),self.res(unit,gates[1],e)
    def eq_unit(self,a,b,e,gates,eq):
        ab,ba=eq
        q=self.res(gates[0],ab,a) # b∨e
        r=self.res(ba,gates[3],a) # ¬b∨e
        u=self.res(q,r,b);assert self.cs[u]==frozenset((e,))
        return u
    def and_cong(self,a,b,c,d,g,h,ga,ha,eq1,eq2):
        ab,ba=eq1;cd,dc=eq2
        # g=a∧c, h=b∧d
        x=self.res(ga[0],ab,a);y=self.res(ga[1],cd,c)
        z=self.res(x,ha[2],b);gh=self.res(y,z,d)
        x=self.res(ha[0],ba,b);y=self.res(ha[1],dc,d)
        z=self.res(x,ga[2],a);hg=self.res(y,z,c)
        assert self.cs[gh]==frozenset((-g,h))
        assert self.cs[hg]==frozenset((-h,g))
        return gh,hg
    def not_cong(self,a,b,g,h,ga,ha,eq):
        ab,ba=eq
        # g→¬a→¬b→h
        x=self.res(ba,ga[0],a); gh=self.res(ha[1],x,b)
        x=self.res(ab,ha[0],b); hg=self.res(ga[1],x,a)
        assert self.cs[gh]==frozenset((-g,h))
        assert self.cs[hg]==frozenset((-h,g))
        return gh,hg
    def raw(self):
        z=[]
        for c in self.axioms:
            z += [0,0,0]
            for x in sorted(c):
                z += [0,1,0 if x>0 else 1]+[1,0,0]*abs(x)+[1,0,1]
            z += [0,0,1]
        return tuple(z+[1])
fixtures=steps=0
for _ in range(120):
    P=Proof()
    # paired input bit equations from direct equality roots
    a,b,c,d=[P.var()for _ in range(4)]
    e1,eg1=P.xnor(a,b);e2,eg2=P.xnor(c,d)
    u1=P.ax(e1);u2=P.ax(e2)
    eq1=P.bit_eq_from_unit(eg1,u1,e1);eq2=P.bit_eq_from_unit(eg2,u2,e2)
    paired=[(a,b,eq1),(c,d,eq2)]
    for _ in range(rng.randrange(1,12)):
        a,b,eq1=rng.choice(paired)
        if rng.randrange(2):
            g,ga=P.not_(a);h,ha=P.not_(b)
            eq=P.not_cong(a,b,g,h,ga,ha,eq1)
        else:
            # choose distinct pair to keep local fixture aliases simple
            others=[z for z in paired if z[0]!=a]
            c,d,eq2=rng.choice(others)
            g,ga=P.and_(a,c);h,ha=P.and_(b,d)
            eq=P.and_cong(a,b,c,d,g,h,ga,ha,eq1,eq2)
        paired.append((g,h,eq))
    # fresh s-coherence with exact argument equality
    a,b,eq=paired[-1];e,eg=P.xnor(a,b);u=P.eq_unit(a,b,e,eg,eq)
    x,y=P.var(),P.var();eo,eog=P.xnor(x,y)
    coh=P.ax(-e,eo)
    ou=P.res(u,coh,e);xy,yx=P.bit_eq_from_unit(eog,ou,eo)
    # literal distinct constants represented by unit equality endpoints
    ux=P.ax(x);uy=P.ax(-y)
    yy=P.res(ux,xy,x);empty=P.res(yy,uy,y)
    assert P.cs[empty]==frozenset()
    assert P.steps>0 and P.raw()[-1]==1
    fixtures+=1;steps+=P.steps
print('checked joint congruence resolution fixtures',fixtures,'verified local resolution steps',steps)
