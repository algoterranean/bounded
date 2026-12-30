from itertools import product
import random
random.seed(1142)

def truth(form,env):
    tag=form[0]
    if tag=="atom":
        return form[1][tuple(env)]
    if tag=="not":
        return not truth(form[1],env)
    if tag=="and":
        return truth(form[1],env) and truth(form[2],env)
    _,guard,body=form
    vals=[truth(body,env+(x,)) for x in (0,1) if guard[env+(x,)]]
    return any(vals) if tag=="E" else all(vals)

def build(depth,k):
    if depth==0 or random.randrange(4)==0:
        return ("atom",{x:bool(random.getrandbits(1)) for x in product((0,1),repeat=k)})
    tag=random.choice(("not","and","E","A"))
    if tag=="not": return (tag,build(depth-1,k))
    if tag=="and": return (tag,build(depth-1,k),build(depth-1,k))
    return (tag,{x:bool(random.getrandbits(1)) for x in product((0,1),repeat=k+1)},build(depth-1,k+1))

# Finite analog of a local SAT parameter: compile the child truth
# circuit at all free parameter values first, then use its table as
# a new fixed parameter for the outer query.
def compile_local(form,k):
    tag=form[0]
    if tag=="atom": return form[1]
    if tag=="not": return {x:not a for x,a in compile_local(form[1],k).items()}
    if tag=="and":
        a,b=map(lambda f:compile_local(f,k),form[1:])
        return {x:a[x] and b[x] for x in a}
    _,guard,body=form
    inner=compile_local(body,k+1)
    out={}
    for x in product((0,1),repeat=k):
        if tag=="E": tests=[guard[x+(y,)] and inner[x+(y,)] for y in (0,1)]
        else: tests=[guard[x+(y,)] and not inner[x+(y,)] for y in (0,1)]
        # witness search with default; check actual witness output
        picked=next((i for i,v in enumerate(tests) if v),0)
        out[x]=bool(tests[picked]) if tag=="E" else not bool(tests[picked])
    return out

checks=0
for k in range(1,6):
    for t in range(250):
        form=build(random.randint(1,6),k)
        impl=compile_local(form,k)
        for x in product((0,1),repeat=k):
            assert truth(form,x)==impl[x]
            checks+=1
print(f"{checks} finite nested-quantifier/local-search checks")
