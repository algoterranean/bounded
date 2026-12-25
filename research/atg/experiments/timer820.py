"""Finite physical action checks of Z820's unary constant-k five-tape timer subroutine.
This transcribes the finite-state macro actions; it is NOT a full 972-row table serializer.
Each counted row uses legal unit moves and optional marker writes. Operational
loops test scanned symbols (including sentinels), not actual head coordinates.
"""
class Tape:
    def __init__(self):
        self.head=0
        self.ones=set()
    def scan(self):
        return '1' if self.head in self.ones else '_'
    def row(self,move=0,write=None):
        if write=='1': self.ones.add(self.head)
        elif write=='_': self.ones.discard(self.head)
        elif write is not None: raise ValueError(write)
        self.head=max(0,self.head+move)

class Check:
    def __init__(self,n):
        self.data='L'+'0'*n+'R'
        self.pos=0
        self.a=Tape();self.b=Tape();self.rows=0
    def scan_input(self):
        return self.data[self.pos]
    def row(self,inp=0,t1=None,m1=0,w1=None,t2=None,m2=0,w2=None):
        self.rows+=1
        self.pos=min(len(self.data)-1,max(0,self.pos+inp))
        if t1 is not None:t1.row(m1,w1)
        if t2 is not None:t2.row(m2,w2)
    def rewind_input(self):
        while self.scan_input()!='L':self.row(inp=-1)
    def rewind_intact(self,t):
        assert t.scan()=='_'
        self.row(t1=t,m1=-1)
        while t.scan()=='1':self.row(t1=t,m1=-1)
        assert t.head==0
    def erase_from_origin(self,t):
        assert t.scan()=='_'
        self.row(t1=t,m1=1)
        while t.scan()=='1':self.row(t1=t,m1=1)
        self.row(t1=t,m1=-1)
        while t.scan()=='1':self.row(t1=t,m1=-1,w1='_')
        assert t.head==0 and not t.ones
    def initialize(self):
        self.row(t1=self.a,m1=1)
        while True:
            at_right=self.scan_input()=='R'
            self.row(inp=0 if at_right else 1,t1=self.a,m1=1,w1='1')
            if at_right:break
        self.rewind_intact(self.a)
        self.rewind_input()
    def multiply(self,old,new):
        assert old.head==new.head==self.pos==0 and not new.ones
        self.row(t1=new,m1=1)
        while True:
            self.row(t1=old,m1=1)
            while old.scan()=='1':
                self.row(t1=old,m1=1,t2=new,m2=1,w2='1')
            self.rewind_intact(old)
            if self.scan_input()=='R':break
            self.row(inp=1)
        self.erase_from_origin(old)
        self.rewind_intact(new)
        self.rewind_input()
    def make_and_count(self,k):
        self.initialize()
        old,new=self.a,self.b
        for _ in range(k-1):
            self.multiply(old,new)
            old,new=new,old
        n=len(self.data)-2
        expect=(n+2)**k
        assert old.head==new.head==self.pos==0
        assert old.ones==set(range(1,expect+1)) and not new.ones
        prep=self.rows
        self.row(t1=old,m1=1)
        steps=0
        while old.scan()=='1':
            # Source transition stub: timer advances in the same row.
            self.row(t1=old,m1=1)
            steps+=1
        assert steps==expect and old.scan()=='_' and old.head==expect+1
        return prep,steps,self.rows

def main():
    total=0;sim=0;prep=0;cases=0
    for n in range(8):
        for k in range(2,6):
            c=Check(n)
            p,s,r=c.make_and_count(k)
            assert p<=20*k*(n+2)**k
            total+=r;sim+=s;prep+=p;cases+=1
    print(f'PASS Z820 timer macro: {cases} n,k combinations, {prep} preparation rows, {sim} exact timer/source rows, {total} total primitive rows; actual marker and sentinel scans only')
if __name__=='__main__':main()
