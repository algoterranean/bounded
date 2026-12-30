# Exhaustive finite relational checks for the semantic guard/compositional
# certificate lemmas. These are controls, not proof-complexity experiments.
from itertools import product
checks=0
for base in product((0,1), repeat=4): # two proof codes, two formulas
  for R in product((0,1),repeat=3):
    for bad in range(2):
      for truth in product((0,1),repeat=2):
        if truth[bad]: continue
        base_sound=all(not base[p*2+f] or truth[f] for p in range(2) for f in range(2))
        g_sound=base_sound and all(R[x] or truth[bad] for x in range(3))
        assert g_sound==(base_sound and all(R))
        if all(R):
          for f in range(2):
            assert (any(base[p*2+f] for p in range(2)) or
                    any(not R[x] and f==bad for x in range(3)))==any(base[p*2+f] for p in range(2))
        checks+=1
for base in product((0,1),repeat=4):
  for family in product(range(2),repeat=3):
    for truth in product((0,1),repeat=2):
      b=all(not base[p*2+f] or truth[f] for p in range(2) for f in range(2))
      e=all(not base[p*2+f] or truth[f] for p in range(2) for f in range(2)) and all(truth[f] for f in family)
      assert e==(b and all(truth[f] for f in family))
      checks+=1
print(f"{checks} finite proof-relation guard and family-extension controls")
