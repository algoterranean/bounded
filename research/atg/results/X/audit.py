"""Deterministic cross-checks and external adversaries. Run with python3 -B."""
import json
from itertools import product
from pathlib import Path
from random import Random
import sys
sys.dont_write_bytecode=True
if not __debug__:
    raise RuntimeError("enable assertions")
import replica as x
root=Path(__file__).resolve().parents[2]
kit=root/"baseline"/"Track_A"
sys.path.extend([str(kit),str(root/"results"/"E")])
import checks as c
import packets
assert dict(native=c.native(),geometry=c.geometry(),repair=c.repair_checks())==json.loads((kit/"expected.json").read_text())

def compare(e,f,trace=None):
    status,out,t=x.run(e,f,trace)
    assert (status=="accept",out,t)==c.run(e,f)
    return status,out,t

def check_pair(e,f,w):
    y="1"*len(f)+"0"+f+w
    assert x.unpack(y)==(f,w)
    assert x.failure(e,y)==c.W(e,y)
    return x.failure(e,y)

result={"reference_matches_expected":True}
def check_rows():
    checked=0
    for i,a,b in product(range(4),range(3),range(3)):
        # Each one of the 36 second-state rows is uniquely accepting once.
        # Stage 1 clamps left work moves. Stage 2 moves to the desired symbol.
        def fn(s,h,u,v):
            if s==0: return 1,a,b,0,0,0,0
            if s==1: return 2,a,b,1+(i>0),1,1,0
            return (3 if (h,u,v)==(i,a,b) else 4),0,0,1,1,1,2
        e=c.table(3,fn)
        assert x.encode(3,lambda s,h,u,v:fn(s,"^01$".index(h),"_01".index(u),"_01".index(v)))==e
        assert compare(e,["","0","1",""][i])==("accept","1",3)
        checked+=1
    def clamps(s,h,a,b):
        if s==0:return 1,1,2,0,0,0,0
        if s==1:return (2 if (h,a,b)==("^","0","1") else 5),1,2,2,2,2,0
        if s==2:return (3 if (h,a,b)==("$","_","_") else 5),0,0,2,0,0,0
        return (4 if (h,a,b)==("$","0","1") else 5),0,0,0,0,0,0
    trace=[]
    assert compare(x.encode(4,clamps),"",trace)==("accept","",4)
    return dict(rows=checked, boundary_trace=trace)
result.update(check_rows())

def clocks():
    rows=[]
    for f in ("",x.unit):
        d=(len(f)+2)**2
        for q in (d-1,d,d+1):
            e=x.encode(q,lambda s,*args:(s+1,0,0,1,1,1,2*int(bool(f) and s==q-1)))
            status,out,t=compare(e,f)
            assert (status,out,t)==(("accept","1" if f else "",q) if q<=d else ("timeout","",d))
            assert check_pair(e,f,"1" if f else "")==(q>d)
            rows.append((len(f),q,status,out,t))
    return rows
result["clocks"]=clocks()

e=x.encode(1,lambda *args:(1,0,0,1,1,1,2))
bad=["", "0", "111", e+"0",e[:-1],e[:2]+"11"+e[4:]]
for pos in range(len(e)-12,len(e),2):
    bad.append(e[:pos]+"11"+e[pos+2:])
for code in bad:
    assert compare(code,"")==("invalid","",0)
    assert check_pair(code,"","")
result["invalid_tables"]=len(bad)
assert not check_pair(e,x.unit,"") and not check_pair(e,x.unit,"11")
assert not check_pair(e,x.unit,"0")
assert not check_pair(e,x.unit,"1") and check_pair(e,x.negative,"0")
assert compare(e,x.unit)==compare(e,x.unit)==("accept","1",1)
assert x.unpack("1"*15+"0"+x.unit+"1")== (x.unit,"1")
for y in ("","1","1110","0"+"1","10","1100"):
    assert not x.failure(e,y) and not c.W(e,y)
# Outside the binary v1 domain, reference W omits a prefix check.
assert c.W("","x0"+"0") is False
outside="x"+"1"*14+"0"+x.negative+"0"
assert c.W(e,outside) and not x.failure(e,outside)
result["nonbinary_prefix_accepted_only_by_reference"]=outside
count=0
for length in range(16):
    for w in product("01",repeat=length):
        f="".join(w)
        for a in ("","0","1","00","01","10","11"):
            assert x.verify(f,a)==c.V(f,a)
            count+=1
result["short_verifier_cases"]=count
rng=Random(73019)
for _ in range(300):
    q=rng.randint(1,8)
    code=x.encode(q,lambda *args:(rng.randrange(q+2),*(rng.randrange(3) for _ in range(6))))
    f=c.cnf([[rng.choice((-1,1))*rng.randint(1,4) for _ in range(rng.randint(0,4))] for _ in range(rng.randint(0,4))])
    compare(code,f)
    for w in product("01",repeat=c.parse(f)[1]):
        assert x.verify(f,"".join(w))==c.V(f,"".join(w))
result["random_codes"]=300
result["seed"]=73019

taut=c.cnf([[1,-1]])
assert x.verify(taut,"0") and x.verify(taut,"1") and not check_pair(e,taut,"0")
zero=x.encode(1,lambda *args:(1,0,0,1,1,1,1))
assert all(check_pair(zero,f,"1") for f in (x.unit,x.unit*2))
result["escapes"]=dict(planted=x.unit,other=x.negative,tautology=taut,same_witness_distinct_failures=[x.unit,x.unit*2])
padded=[]
for q in (1,2,3,16,64):
    code=x.encode(q,lambda *args:(q,0,0,1,1,1,2))
    assert compare(code,x.unit)==("accept","1",1)
    assert check_pair(code,x.negative,"0")
    padded.append((q,len(code)))
result["padded_one_step"]=padded
traces=[]
for r in (1,2,8,64,256):
    for first in ("0","1"):
        f=first+"0"*(r-1)
        log=[]
        assert compare(c.table(4,packets.table_copy),f,log)==("accept","",3*r+4)
        charge=sum(abs(a-b) for _,(_,a,b),(s,_,u,_),act in log if s==3 and u!="_")
        assert charge==r*r
        copied="".join(str(act[2]-1) for _,_,(s,_,u,_),act in log if s==3 and u!="_")
        assert copied==f
        assert compare(c.table(6,packets.table_keep),f)==("accept",first*r,2*r+3)
    traces.append(dict(bits=r,coordinate_charge=charge,copy=3*r+4,retain=2*r+3))
result["transport"]=traces

def oracle_trial(m):
    # Fresh tuple with one variable per position, unary names and sign/terminator.
    width=4*m
    n=6+3*width*(width+1)//2+6*width
    deadline=(n+2)**2
    record=3*(m+1)**6
    assert deadline<record and deadline+1<2**width
    prior={}
    def query(i):
        return prior.setdefault(i,0)
    assert query(0)==query(0)==query(2)==0
    output=1
    assert output not in prior
    prior[output]=0
    planted=3
    assert planted not in prior
    prior[planted]=1
    assert query(0)==query(2)==query(output)==0 and query(planted)==1
    assert all(query(i)==0 for i in (0,1,2))
    return dict(m=m,width=width,n=n,deadline=deadline,record_length=record,
                probe_order=[0,0,2],unqueried_output=output,planted=planted)
result["fresh_tuple"]=oracle_trial(506)
print(json.dumps(result,indent=2))
