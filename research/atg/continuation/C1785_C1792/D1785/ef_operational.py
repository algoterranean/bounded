"""Macro-free fixed EF program in a generic bounded fold evaluator.

Trace snapshots are literal opcode steps; no EF verification opcode.
JSON fixture encoding; formal version uses stack-parsed framed words.
"""
from pathlib import Path
import importlib.util,sys,json,copy,itertools
p=Path(__file__).resolve().parents[2]/"C1513_C1520"/"A1518"/"proofkeys.py"
sp=importlib.util.spec_from_file_location("d1785pinned",p)
A=importlib.util.module_from_spec(sp);sys.modules[sp.name]=A;sp.loader.exec_module(A)
v=lambda x:["v",x]; n=lambda x:["n",x]; imp=lambda x,y:["i",x,y]
con=lambda x,y:["a",x,y]; dis=lambda x,y:["o",x,y]
T=["t"]; B=["f"]; M=lambda x:["m",x]
X,Y,Z=map(M,range(3))
SCHEMAS=[imp(X,imp(Y,X)),
 imp(imp(X,imp(Y,Z)),imp(imp(X,Y),imp(X,Z))),
 imp(imp(n(Y),n(X)),imp(X,Y)),
 imp(con(X,Y),X),imp(con(X,Y),Y),imp(X,imp(Y,con(X,Y))),
 imp(X,dis(X,Y)),imp(Y,dis(X,Y)),
 imp(imp(X,Z),imp(imp(Y,Z),imp(dis(X,Y),Z))),
 T,n(B),n(con(X,n(X)))]
def formula(f):
    if not isinstance(f,list) or not f:return False
    k=f[0]
    if k in ("t","f"):return len(f)==1
    if k=="v":return len(f)==2 and type(f[1]) is int and f[1]>=0
    if k=="n":return len(f)==2 and formula(f[1])
    return k in ("i","a","o") and len(f)==3 and formula(f[1]) and formula(f[2])
def varslist(f):
    if not formula(f):return []
    if f[0]=="v":return [f[1]]
    return sorted(set(x for sub in f[1:] for x in varslist(sub)))
def matches(p,f,env):
    if p[0]=="m":
        j=p[1]
        if j in env:return env[j]==f
        env[j]=f;return True
    if not isinstance(f,list) or len(f)!=len(p) or f[0]!=p[0]:return False
    return all(matches(a,b,env) for a,b in zip(p[1:],f[1:]))
def foldf(xs,join,unit):
    if not xs:return unit
    r=xs[0]
    for x in xs[1:]:r=join(r,x)
    return r
def rawgoal(F):
    C=A.parse(F)
    if C is None:return None
    return n(foldf([foldf([v(i) if s else n(v(i)) for i,s in c],dis,B) for c in C],con,T))
def serial(z):return json.dumps(z,sort_keys=True,separators=(",",":"))
def decode(z):
    try:
        a=json.loads(z);return a if isinstance(a,list) and serial(a)==z else None
    except (ValueError,TypeError,RecursionError):return None
def idx(a,i):
    return a[i] if isinstance(a,list) and type(i) is int and 0<=i<len(a) else None
def op(o,args):
    if o=="rawgoal":return rawgoal(args[0])
    if o=="decode":return decode(args[0])
    if o=="formula":return formula(args[0])
    if o=="islist":return isinstance(args[0],list)
    if o=="idx":return idx(*args)
    if o=="len":return len(args[0]) if isinstance(args[0],list) else -1
    if o=="last":return args[0][-1] if isinstance(args[0],list) and args[0] else None
    if o=="vars":return varslist(args[0])
    if o=="union":return sorted(set(args[0])|set(args[1]))
    if o=="notin":return type(args[0]) is int and args[0] not in args[1]
    if o=="isnat":return type(args[0]) is int and args[0]>=0
    if o=="eq":return args[0]==args[1]
    if o=="and":return all(x is True for x in args)
    if o=="or":return any(x is True for x in args)
    if o=="app":return args[0]+[args[1]]
    if o=="mkvar":return v(args[0])
    if o=="mkimp":return imp(*args)
    if o=="mkcon":return con(*args)
    if o=="matchany":return formula(args[1]) and any(matches(p,args[1],{}) for p in args[0])
    raise ValueError("bad opcode")
# Generic instruction syntax register target, op name, argument registers/constants.
def I(dst,tag,*args):return [dst,tag,list(args)]
def C(x):return ["const",x]
INIT_RAW=[I("goal","rawgoal","F")]
INIT_GOAL=[]
INIT=[I("P","decode","z"),I("goodP","islist","P"),I("goodG","formula","goal"),
      I("ok","and","goodP","goodG"),I("seen","vars","goal"),I("prev","app",C([]),C(None))]
# prev has dummy at index0; actual line indices one-based.
BODY=[I("rlen","len","row"),I("shape","eq","rlen",C(4)),I("rule","idx","row",C(0)),I("f","idx","row",C(1)),
      I("u","idx","row",C(2)),I("a","idx","row",C(3)),
      I("goodf","formula","f"),
      I("isax","eq","rule",C("ax")),I("schema","matchany",C(SCHEMAS),"f"),I("ax","and","isax","schema"),
      I("ismp","eq","rule",C("mp")),I("left","idx","prev","u"),I("right","idx","prev","a"),
      I("goodleft","formula","left"),I("goodright","formula","right"),
      I("expectmp","mkimp","left","f"),I("matchmp","eq","right","expectmp"),
      I("mp","and","ismp","goodleft","goodright","matchmp"),
      I("isext","eq","rule",C("ext")),I("goodu","isnat","u"),I("gooda","formula","a"),
      I("fresh","notin","u","seen"),I("av","vars","a"),I("freshA","notin","u","av"),
      I("uv","mkvar","u"),I("e1","mkimp","uv","a"),I("e2","mkimp","a","uv"),I("ef","mkcon","e1","e2"),
      I("matchext","eq","f","ef"),I("ext","and","isext","goodu","gooda","fresh","freshA","matchext"),
      I("lineok","or","ax","mp","ext"),I("ok","and","ok","shape","goodf","lineok"),
      I("prev","app","prev","f"),I("fv","vars","f"),I("seen","union","seen","fv")]
FINAL=[I("last","last","prev"),I("eqgoal","eq","last","goal"),I("result","and","ok","eqgoal")]
def code(raw=True):return [INIT_RAW+INIT if raw else INIT_GOAL+INIT,"P","row",BODY,FINAL]
def instruction(i,env):
    dst,o,args=i
    vals=[a[1] if isinstance(a,list) and len(a)==2 and a[0]=="const" else env[a] for a in args]
    env[dst]=op(o,vals)
    return [dst,o,copy.deepcopy(vals),copy.deepcopy(env[dst])]
def run(e,inputs):
    env=copy.deepcopy(inputs);rows=[]
    init,source,item,body,finish=e
    for i in init:rows.append(instruction(i,env))
    vals=copy.deepcopy(env[source])
    for x in vals if isinstance(vals,list) else []:
        env[item]=x
        for i in body:rows.append(instruction(i,env))
    for i in finish:rows.append(instruction(i,env))
    return env["result"] is True,rows
def check(e,inputs,h):
    """Check exact schedule and local opcode equations for supplied trace.
    Recomputes only each local operation on supplied explicit fields."""
    env=copy.deepcopy(inputs);t=0
    init,source,item,body,finish=e
    def consume(i):
        nonlocal env,t
        if t>=len(h):return False
        # Invariant env is previous supplied validated environment; check next.
        row=instruction(i,env)
        if row!=h[t]:return False
        t+=1;return True
    if not all(consume(i) for i in init):return False
    vals=copy.deepcopy(env[source])
    for x in vals if isinstance(vals,list) else []:
        env[item]=x
        if not all(consume(i) for i in body):return False
    return all(consume(i) for i in finish) and t==len(h) and env["result"] is True
def ax(f):return ["ax",f,None,None]
def mp(f,i,j):return ["mp",f,i,j]
def ext(u,a):return ["ext",con(imp(v(u),a),imp(a,v(u))),u,a]
def project(H0,P,depth):
    # H_j=H_(j-1) and T; each projection literal fixed schema + MP.
    hs=[H0]
    for _ in range(depth):hs.append(con(hs[-1],T))
    Q=copy.deepcopy(P);prev=len(Q)
    for j in reversed(range(1,len(hs))):
        Q.append(ax(imp(hs[j],hs[j-1])));Q.append(mp(hs[j-1],prev,len(Q)));prev=len(Q)
    return hs[-1],Q
def padproof(H0,P,depth):
    Q=copy.deepcopy(P);H=H0;old=len(Q)
    for _ in range(depth):
        G=con(H,T);rule=imp(H,imp(T,G));Q.append(ax(rule))
        Q.append(mp(imp(T,G),old,len(Q)));middle=len(Q)
        Q.append(ax(T));Q.append(mp(G,len(Q),middle));H=G;old=len(Q)
    return H,Q
tests=trace_rows=0
for F in (A.encode(((),)), A.encode((((0,1),),((0,0),)))):
    H=rawgoal(F)
    for proof in ([ax(H)],[ext(7,v(0)),ax(H)]):
        inp={"p":"irrelevant","F":F,"z":serial(proof)}
        yes,h=run(code(),inp);assert yes and check(code(),inp,h);tests+=1;trace_rows+=len(h)
        damaged=copy.deepcopy(h);damaged[-1][-1]=False
        assert not check(code(),inp,damaged)
        assert not check(code(),inp,h+h[-1:])
        for depth in (1,2,4):
            G,Q=padproof(H,proof,depth)
            gi={"goal":G,"z":serial(Q),"p":""};yes,z=run(code(False),gi);assert yes and check(code(False),gi,z);trace_rows+=len(z)
            G2,R=project(H,Q,depth);assert G2==G
            hi={"goal":H,"z":serial(R),"p":""};yes,z=run(code(False),hi);assert yes and check(code(False),hi,z);trace_rows+=len(z);tests+=2
# Reject extension that uses a goal variable and invalid axiom.
F=A.encode((((0,1),),));H=rawgoal(F)
for proof in ([ax(H)],[ext(0,n(v(0))),ax(H)]):
    inp={"p":"","F":F,"z":serial(proof)};yes,h=run(code(),inp);assert not yes and not check(code(),inp,h)
print(dict(actual_positive_checker_cases=tests,local_opcode_trace_rows=trace_rows,malformed_or_extra_row_rejects=10,
           generic_opcodes=len(set(i[1] for i in INIT_RAW+INIT+BODY+FINAL)),schema_count=len(SCHEMAS)))
