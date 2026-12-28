"""Concrete original native two-class fixture of the self-guard fold.
The general recursive program is a mathematical compiler theorem; this
fixture materializes a simple prefix classifier with the same behavior
and verifies recursive source replay against actual physical trajectories."""
from pathlib import Path
import importlib.util,sys
P=Path(__file__).resolve().parents[2]/"C1553_C1560"/"D1553"/"factory.py"
sp=importlib.util.spec_from_file_location("fold_native_fixture",P)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
mark,enc,verify=A.mark,A.enc,A.verify
TAUT=enc((((0,0),(0,1)),));FALSE=enc(((),))
X=(TAUT,FALSE); E,physical,(decoded,b)=A.make(X,(1,0))
assert decoded==X
first=A.F(0,decoded[0])
def source(i,replies,mode):
    if i==0:return first,()
    # Later literal raw padding uses actual earlier terminal clock.
    if mode=="repeat":return first,mark((0,1))
    return A.F(1,decoded[1],(replies[0][1]%2,E[-2])),()
def actual_w(f):
    from itertools import product
    return next((mark(a) for a in product((0,1),repeat=A.width(A.parse(f))) if verify(f,mark(a))),None)

class Replay:
    def __init__(self,mode):
        self.mode=mode;self.calls=0;self.maxdepth=0;self.stops=[];self.guard=0
    def code_behavior(self,key,depth=0): # exact fold abstract logic on concrete fixture
        self.calls+=1;self.maxdepth=max(self.maxdepth,depth)
        prefix=[];seen={}
        for i in range(2):
            F,w=source(i,prefix,self.mode)
            if F==key:
                # class0 baseline always YES; terminal fresh false key
                # conditional guard universal-valid in this fixture.
                if i==0:return True
                if verify(F,w):return True
                assert actual_w(F) is None # fixture independently establishes guard, not winning W
                self.guard+=1
                return False
            if i==1:return True # off-path default (not compared on physical arbitrary class tags)
            if (F,w) in seen:r=seen[F,w]
            else:
                y=self.code_behavior(F,depth+1)
                sign,t=physical(F);assert y==sign
                W=None if self.mode=="missing_provider" else actual_w(F)
                if y and W is None:
                    self.stops.append((i,"provider"));return True
                assert y or not verify(F,w)
                r=(y,t,W);seen[F,w]=r
            prefix.append(r)
        return True
    def run(self):
        y=self.code_behavior(first);assert y and physical(first)[0]
        _,t=physical(first)
        G,w=source(1,[(y,t,actual_w(first))],self.mode)
        yG=self.code_behavior(G)
        if self.mode=="missing_provider":
            assert yG and self.stops
            # actual fixture physical table is the successful fold variant;
            # stopping provider variant needs modified default table and is
            # not counted as an actual physical match.
            return
        assert yG==physical(G)[0]
        assert (actual_w(G) is not None)==yG
        if self.mode=="repeat":assert self.guard==0
        else:assert self.guard==1 and self.maxdepth==1
for mode in ("fresh","repeat","missing_provider"):
    R=Replay(mode);R.run();print(mode,dict(calls=R.calls,maxdepth=R.maxdepth,guard=R.guard,stops=R.stops))
print("literal payload code bits",len(E),"verified source first terminal and renewed exact-code fold paths")
