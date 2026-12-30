from itertools import product
import random
# Four exact classes, each with 2 aliases. Witnesses are valid exactly on
# positive classes. Metadata archive never contains a negative class.
checks = repairs = recipe_calls = 0
for sat in product((0,1),repeat=4):
 for mask in range(16):
  if any(mask>>i&1 and not sat[i] for i in range(4)): continue
  for k,alias,w2,k3,alias3,w3 in product(range(4),range(2),range(2),range(4),range(2),range(2)):
   known=bool(mask>>k&1)
   valid2=bool(w2 and sat[k]);valid3=bool(w3 and sat[k3])
   call_recipe=known
   recipe_calls += call_recipe
   if not known: assert not call_recipe
   yes2=known or valid2
   assert not yes2 or sat[k]
   if k3!=k:
    # Different raw alias of same class is also allowed positive; replay
    # actually forces arbitrary third distinct raw key to pass.
    fail=False
   elif alias3!=alias:
    fail=False
   else:
    fail=not yes2 and valid3
   if fail:
    assert not known and not valid2 and sat[k]
    assert not (mask>>k&1)
    mask2=mask|(1<<k)
    assert mask2!=mask
    repairs+=1
   checks+=1
print(f'{checks} archive/alias cells, {recipe_calls} matched recipe calls, {repairs} fresh real-upgrade cells')
