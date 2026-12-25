#!/usr/bin/env python3
"""Finite controls for R350 signed-name subset projection; not native simulation."""
from itertools import combinations
import random

def value(lit, output):
    idx, sign = lit
    return output[idx-1] == sign

def projected_false(selected, emitted):
    # Emitted bits come in absolute output index order, regardless of input visits.
    flag = False
    for idx, bit in enumerate(emitted, 1):
        flag |= (idx, bit) in selected
    return not flag

def parser_matches(selected, formula, r, exact=False):
    # Test occurrence with the same presence-mask / outside-signature convention.
    selected = set(selected)
    for clause in formula:
        mask = {lit for lit in clause if lit in selected}
        outside = any(lit not in selected for lit in clause)
        if mask == selected and (not outside or (len(selected) == r and not exact)):
            return True
    return False

def accepts_literal(formula, output, r, exact=False):
    # For these finite controls, enumerate signatures only from actual clauses.
    # The automaton instead guesses L once globally.
    for clause in formula:
        literals = sorted(set(clause))
        for subset in combinations(literals, min(len(literals),r)):
            if not subset or len({j for j,_ in subset}) != len(subset):
                continue
            if parser_matches(subset, formula, r, exact) and projected_false(subset,output):
                return True
    return False

def truth(formula, output):
    return all(any(value(lit,output) for lit in clause) for clause in formula)

def main():
    rng = random.Random(350)
    checked = 0
    overcounts = 0
    for _ in range(2000):
        m = rng.randrange(1,70)
        formula = [[(rng.randrange(1,m+1), rng.randrange(2))
                    for _ in range(rng.randrange(1,10))]
                   for _ in range(rng.randrange(1,8))]
        # Add a high name even if other names are ordered arbitrarily.
        formula[rng.randrange(len(formula))].append((m,rng.randrange(2)))
        output = tuple(rng.randrange(2) for _ in range(m))
        r = rng.randrange(1,5)
        failure = not truth(formula, output)
        upper = accepts_literal(formula,output,r)
        assert not failure or upper
        overcounts += upper and not failure
        if max(len(set(clause)) for clause in formula) <= r:
            assert accepts_literal(formula,output,r,True) == failure
        # Arbitrary-order template-covered positivity: all positive template.
        positive = [[*clause,(rng.randrange(1,m+1),1)] for clause in formula]
        assert truth(positive,(1,)*m)
        # Exact full signatures at arbitrary high names and arbitrary clause order.
        small = [clause[:r] for clause in formula]
        assert accepts_literal(small,output,r,True) == (not truth(small,output))
        checked += 1
    # Empty conjunction verifies; empty clause cannot be positively witnessed.
    assert truth([],()) and not truth([[]],())
    assert not any(not clause for clause in [])
    assert any(not clause for clause in [[]])
    # Explicitly separate the upper condition from true failure.
    wide = [[(50,0),(49,0),(48,1)]]
    y = (1,)*50
    assert truth(wide,y) and accepts_literal(wide,y,2)
    assert not accepts_literal(wide,y,2,True)
    print(f'R350: {checked} random high-name controls passed; {overcounts} deliberate upper overcounts.')

if __name__ == '__main__':
    main()
