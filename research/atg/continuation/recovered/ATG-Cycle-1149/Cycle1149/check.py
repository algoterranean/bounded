from itertools import product
# Node numbering as a full binary tree, root zero.
# Verify every possible Boolean assignment to internal verdicts and leaves
# for n<=3; if leaf values and branch recurrence hold, witness reconstruction works.
good=tests=0
for n in range(4):
    count=(1<<(n+1))-1;leaf=(1<<n)-1
    for bits in range(1<<count):
        y=[(bits>>i)&1 for i in range(count)]
        ok=all(y[i]==(y[2*i+1] or y[2*i+2]) for i in range(leaf))
        tests+=1
        if ok:
            good+=1
            assert y[0]==int(any(y[leaf:]))
            if y[0]:
                i=0
                while i<leaf:i=2*i+(1 if y[2*i+1] else 2)
                assert y[i]
# Model-agnostic universal window checker: all tiny verifier tables,
# verdicts, and supplied search outputs. Transfer does not need SAT oracle.
wc=passed=0
for bits in range(1<<9):
    V=lambda f,w: bool(bits>>(3*f+w)&1)
    for verdict in product((False,True),repeat=3):
        for out in product(range(3),repeat=3):
            no_false_no=all(not V(f,w) or verdict[f] for f in range(3) for w in range(3))
            no_false_yes=all(not verdict[f] or V(f,out[f]) for f in range(3))
            if no_false_no and no_false_yes:
                assert all(verdict[f]==any(V(f,w) for w in range(3)) for f in range(3))
                passed+=1
            wc+=1
print(f'recurrence tables={tests}, valid={good}; universal-check window cases={wc}, valid={passed}; all passed')
