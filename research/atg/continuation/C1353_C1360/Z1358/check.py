#!/usr/bin/env python3
from itertools import product
# Small strict-rank graph enumeration, including self loops.
rank_cases=bad_cycles=0
for ranks in product(range(3),repeat=4):
    for target,child in product(range(4),repeat=2):
        if ranks[child]>=ranks[target]:
            continue
        rank_cases+=1
        assert target!=child
        for nxt in range(4):
            if ranks[nxt]<ranks[child]:
                assert ranks[nxt]<ranks[target] and nxt!=target
                bad_cycles+=1
# Exact same-key bounded simulation toy: a finite state machine's
# prefix/terminal is obtained by stepping, even if queried key is itself.
sim_cases=0
for trans in product(range(3),repeat=3):
  for start in range(3):
    for fuel in range(7):
      states=[start]
      while len(states)-1<fuel and states[-1]!=2:
        states.append(trans[states[-1]])
      assert len(states)-1<=fuel
      assert all(trans[x]==y for x,y in zip(states,states[1:]))
      if states[-1]!=2:
        assert len(states)-1==fuel
      sim_cases+=1
print(f'{rank_cases} rank edge controls; {bad_cycles} strict path controls; {sim_cases} exact bounded-step controls')
