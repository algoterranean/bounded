"""Finite exact skeleton/pattern matching control for PI200 §6 (tiny sound implicational basis)."""
from itertools import product

# Term nodes are ('v',fresh id) for schematic unknowns, ('i',left,right),
# and ('a',literal atom) in the target. Explicit small control only.
def Var(i):return ('v',i)
def Imp(a,b):return ('i',a,b)
def Atom(a):return ('a',a)
def isvar(t):return t[0]=='v'
def deref(t,env):
    while isvar(t) and t in env:t=env[t]
    return t

def occurs(v,t,env,seen=None):
    t=deref(t,env)
    if t==v:return True
    if isvar(t):return False
    return t[0]=='i' and (occurs(v,t[1],env) or occurs(v,t[2],env))
def unify(eqs):
    env={};eqs=list(eqs)
    while eqs:
        a,b=eqs.pop();a=deref(a,env);b=deref(b,env)
        if a==b:continue
        if isvar(b) and not isvar(a):a,b=b,a
        if isvar(a):
            if occurs(a,b,env):return None
            env[a]=b;continue
        if a[0]!=b[0] or a[0]!='i':return None
        eqs += [(a[1],b[1]),(a[2],b[2])]
    return env

def match(h,f,env,mp=None):
    if mp is None:mp={}
    h=deref(h,env)
    if isvar(h):
        if h in mp:return mp[h]==f
        mp[h]=f;return True
    return f[0]==h[0]=='i' and match(h[1],f[1],env,mp) and match(h[2],f[2],env,mp)

def skeletons(n,lines=()):
    if len(lines)==n:yield lines;return
    i=len(lines)
    for r in ('ID','K'):
        yield from skeletons(n,lines+((r,),))
    for j,k in product(range(i),repeat=2):
        yield from skeletons(n,lines+(('MP',j,k),))
def equations(skel):
    lines=[Var(('line',i)) for i in range(len(skel))];eq=[]
    for i,r in enumerate(skel):
        p=Var(('p',i));q=Var(('q',i))
        if r[0]=='ID':eq.append((lines[i],Imp(p,p)))
        elif r[0]=='K':eq.append((lines[i],Imp(p,Imp(q,p))))
        else:
            _,j,k=r
            eq += [(lines[k],Imp(lines[j],lines[i]))]
    return lines[-1],eq

def decide(f,s):
    tries=0
    for n in range(1,s+1):
        for sk in skeletons(n):
            tries+=1;h,e=equations(sk);env=unify(e)
            if env is not None and match(h,f,env):return n,tries
    return None,tries
x,y=Atom('x'),Atom('y')
G=Imp(Imp(x,y),Imp(y,x))
checks=[(Imp(x,x),1),(Imp(G,G),1),(Imp(G,Imp(y,G)),1),(Imp(y,Imp(x,x)),3),(x,None),(Imp(x,y),None)]
trials=0
for f,want in checks:
    got,n=decide(f,4);assert got==want,(f,got,want);trials+=n
# occurs check: variable cannot equal its own strict compound.
v=Var(0);assert unify([(v,Imp(v,v))]) is None
print('PI200 short-line skeleton controls',len(checks),'enumerated rule-reference skeletons',trials,'occurs check passed')
