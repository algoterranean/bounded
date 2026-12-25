"""D252 finite raw-token repair/length control; not a native trace proof."""
from random import Random
from batches99 import clause, literal, parse


def check(tokens, assignment):
    _, cnf = parse(tokens)
    M = max((i for c in cnf for i, _ in c), default=0)
    assert len(assignment) == M
    assert all(any(assignment[i-1] == b for i,b in c) for c in cnf)
    return M


def prefix(tokens, assignment, r):
    cuts, _ = parse(tokens)
    k = (r+2)//3
    out = tokens[:k]
    state = cuts[k]
    if state:
        out += [[], [], [4,5], [5]][state]
        out += literal(1, assignment[0] if assignment else 0) + [1]
    M = max((i for c in parse(out)[1] for i,_ in c), default=0)
    a=(assignment+[0]*M)[:M]
    check(out,a)
    assert 3*len(out)<=r+20
    return out,a


def force(tokens,a,C):
    M=check(tokens,a)
    if M<=C:
        tokens=tokens+clause([(C+1,1)])
        a=a+[0]*(C-M)+[1]
    assert check(tokens,a)>C
    return tokens,a


rng=Random(252); count=0
for k in range(90):
    a=[rng.randrange(2) for _ in range(1+k%7)]
    cs=[]
    for _ in range(1+k%5):
        j=rng.randrange(len(a))+1
        terms=[(j,a[j-1])]+[(rng.randrange(len(a))+1,rng.randrange(2)) for __ in range(k%4)]
        rng.shuffle(terms)
        cs.append(clause(terms))
    cs.append(clause([(len(a),a[-1])]))
    tokens=sum(cs,[])
    if k==0: tokens,a=[],[]
    check(tokens,a)
    raw=''.join(f'{i:03b}' for i in tokens)
    for r in range(len(raw)+1):
        p,g=prefix(tokens,a,r)
        for C in (0,len(a),len(a)+4,2*len(a)+20):
            x,u=force(p,g,C); y,v=force(tokens,a,C)
            G,b=min(((x,u),(y,v)),key=lambda t:len(t[0]))
            Graw=''.join(f'{i:03b}' for i in G)
            assert Graw[:r]==raw[:r]
            assert len(Graw)<=min(len(raw)+3*C+15,r+3*C+35)
            assert check(G,b)>C
            count+=1
print('D252 bounded output common misses:', count)
