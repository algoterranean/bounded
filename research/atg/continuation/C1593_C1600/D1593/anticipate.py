"""Speculative bit-access source anticipation and actual native clock fixture.
Only final original raw witness validation accepts a speculative result."""
from pathlib import Path
import importlib.util,sys,itertools
P=Path(__file__).resolve().parents[2]/"C1529_C1536"/"A1534"/"controls.py"
sp=importlib.util.spec_from_file_location("anticipate_native",P)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)

class Abort(Exception):pass
class View:
    def __init__(self,stream,limit,steps):
        self.stream=stream;self.limit=limit;self.steps=steps;self.n=0;self.cache={}
    def tick(self):
        self.steps-=1
        if self.steps<0:raise Abort
    def read(self,field,addr):
        self.tick()
        k=(field,addr)
        if k not in self.cache:
            if self.n>=self.limit:raise Abort
            self.cache[k]=self.stream[self.n];self.n+=1
        return self.cache[k]
def search(F,source,b,T):
    controls=0
    for bits in itertools.product((0,1),repeat=b):
        V=View(bits,b,T);controls+=1
        try:G,w=source(V)
        except Abort:continue
        if G==F and A.verify(F,w):return w,controls,V.n
    return None,controls,0

def make_key(bit):return A.tag(0,A.encode((((0,bit),),)))
_,no=A.make_dfa((0,))
_,yes=A.make_dfa((1,))
_,t0=no(make_key(0));F=make_key(t0%2)
sg,tm=no(F);assert not sg and tm==t0
# A recorded actual prior terminal time is a true original reply field;
# source reads a sign-dependent bit address, not whole physical record.
def term(V):
    sign=V.read("earlier_sign",0)
    z=V.read("earlier_elapsed",sign)
    # repeated address is genuinely memoized, not additional new bit
    assert z==V.read("earlier_elapsed",sign)
    V.tick()
    return F,A.mark((0,z))
actual_bits={( "earlier_sign",0):0,("earlier_elapsed",0):tm&1,("earlier_elapsed",1):(tm>>1)&1}
class Actual(View):
    def __init__(self,actual):self.actual=actual;self.cache={};self.steps=99;self.n=0
    def read(self,f,a):
        self.tick();key=(f,a)
        if key not in self.cache:self.cache[key]=self.actual[key];self.n+=1
        return self.cache[key]
G,w=term(Actual(actual_bits));assert G==F and A.verify(F,w)
assert not A.verify(F,())  # first challenge invalid, actual NO passes
assert not sg and A.verify(F,w)  # delayed valid repeated challenge fails
fail,_,_=search(F,term,1,9);assert fail is None
short,_,_=search(F,term,2,2);assert short is None
found,c,n=search(F,term,2,9);assert found is not None and A.verify(F,found)
# Anticipating physical variant is actual YES on exact same raw query.
# In the general self-specializer F may itself depend on exact e, and the
# proof applies within that fixed code. Here the fixture word is stable.
newsign,newt=yes(F);assert newsign
actual_new={("earlier_sign",0):1,("earlier_elapsed",0):newt&1,("earlier_elapsed",1):(newt>>1)&1}
G2,w2=term(Actual(actual_new));assert G2==F
# Physical YES + stored witness found always passes any new challenge.
assert A.verify(F,found)
print(dict(physical_runs=3,initial_no_elapsed=tm,anticipated_yes_elapsed=newt,actual_late_witness=w,
           speculative_valid_witness=found,streams_to_find=c,distinct_guesses=n,
           one_bit_cap_rejected=True,short_time_cap_rejected=True))
# General read-affecting example with exact actual raw query, one-bit output
# but complete bitwise parity read. No automatic compression by output length.
def parity_term(V):
    z=0
    for j in range(8):z^=V.read("future_payload",j)
    return F,A.mark((0,z))
assert search(F,parity_term,7,20)[0] is None
assert search(F,parity_term,8,20)[0] is not None
# Dynamic bit-address check for all actual streams; memoization and correct
# transcript induction ensure exact output regardless unread positions.
for bits in itertools.product((0,1),repeat=4):
    actual={("future",j):bits[j] for j in range(4)}
    def dynamic(V):
        a=V.read("future",0); k=1+a
        b=V.read("future",k); c=V.read("future",3-b)
        return F,A.mark((0,c))
    V=Actual(actual);_,w=dynamic(V)
    if A.verify(F,w):assert search(F,dynamic,3,10)[0] is not None
print("8-bit parity obstruction; 16 adaptive actual transcript checks")
