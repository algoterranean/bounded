"""PI200 §7 tiny EF rigid-atom unification/freshness controls."""
def V(n):return ('v',n)
def R(n):return ('a',n)
def I(a,b):return ('imp',a,b)
def E(a,b):return ('iff',a,b)
def isvar(t):return t[0]=='v'
def deref(t,env):
    while isvar(t) and t in env:t=env[t]
    return t
def contains(a,b,env):
    b=deref(b,env)
    return a==b or (b[0] in ('imp','iff') and (contains(a,b[1],env) or contains(a,b[2],env)))
def unify(eq):
    env={};q=list(eq)
    while q:
        a,b=q.pop();a=deref(a,env);b=deref(b,env)
        if a==b:continue
        if isvar(b) and not isvar(a):a,b=b,a
        if isvar(a):
            if contains(a,b,env):return None
            env[a]=b;continue
        if a[0]!=b[0] or a[0] not in ('imp','iff'):return None
        q.extend([(a[1],b[1]),(a[2],b[2])])
    return env

def match(t,f,env,seen):
    t=deref(t,env)
    if isvar(t):
        if t in seen:return seen[t]==f
        seen[t]=f;return True
    if t[0]=='a':return t==f
    return t[0]==f[0] and match(t[1],f[1],env,seen) and match(t[2],f[2],env,seen)

def certify(lines,eq,extensions,target):
    e=unify(eq)
    if e is None:return False
    for i,z,rhs in extensions:
        if any(contains(z,x,e) for x in lines[:i]+[rhs,lines[-1]]):return False
        if contains(z,target,{}):return False
    return match(lines[-1],target,e,{})
x,y=R('x'),R('y');z=R('ext#0');w=R('ext#1')
a,b,c=V('line0'),V('line1'),V('line2');u,v=V('rhs'),V('p')
# An unused fresh extension plus ordinary ID axiom can prove x→x.
assert certify([a,b],[(a,E(z,u)),(b,I(v,v))],[(0,z,u)],I(x,x))
# Final theorem cannot contain the extension atom, even under a literal match.
assert not certify([a],[(a,E(z,x))],[(0,z,x)],E(z,x))
# Actual earlier-use and self-RHS violations detected on unified graph.
assert not certify([a,b,c],[(a,I(z,z)),(b,E(z,u)),(c,I(v,v))],[(1,z,u)],I(x,x))
assert not certify([a,b],[(a,E(z,I(z,x))),(b,I(v,v))],[(0,z,I(z,x))],I(x,x))
assert unify([(z,w)]) is None
assert unify([(u,I(u,x))]) is None
# Matching repeated ordinary residual must be consistent and cannot introduce a rigid atom from target.
assert match(I(v,v),I(x,x),{}, {}) and not match(I(v,v),I(x,y),{}, {})
print('PI200 EF rigid controls 8: valid extension, final/earlier/RHS freshness, distinct atoms, occurs, repeated match')
