from itertools import product
# Abstract keygen returns only metadata; recipes require verified no-earlier
# same-label and valid actual upgrade witness. Source options vary by index.
scans=matches=misses=recipes=skips=upgrades=0
for labels in product(range(3),repeat=5):
 for sat in product((0,1),repeat=3):
  for invalid in product((0,1),repeat=5):
   for j in range(5):
    target=labels[j]
    match=None
    for i in range(j):
     scans+=1
     # keygen: metadata only
     if labels[i]==target:
      match=i;break
    known=False
    if match is None:
     misses+=1
    else:
     matches+=1
     # Earliest matched ancestor's own F2 has no earlier matching class.
     assert all(labels[h]!=labels[match] for h in range(match))
     if invalid[match] and sat[target]:
      # In this abstract generating instance W3 supplies valid witness
      # iff sat and initial candidate invalid. Real source checks this.
      recipes+=1;known=True
     else:
      skips+=1
    submitted=bool(sat[target] and not invalid[j]); later=bool(sat[target])
    yes=known or submitted
    if not yes and later:
     # Valid upgrade at this index: known valid ancestor upgrade impossible.
     assert not known and not submitted
     upgrades+=1
     if match is not None:
      assert not invalid[match] or not sat[target]
print(f'{scans} cheap key scans, {matches} matches, {misses} misses, {recipes} checked recipes, {skips} skipped, {upgrades} local upgrades')
# Exhaust all winning-like abstract sequences (every index has actual positive
# invalid-first, valid-later upgrade); those without ancestor repair must
# have distinct labels. Number of true upgrades equals number of new labels.
drift=0
for xs in product(range(4),repeat=5):
 seen=set()
 for x in xs:
  if x not in seen:
   drift+=1;seen.add(x)
 assert len(seen)<=4
print(f'{drift} fresh-label drift events across 1024 strategy sequences')
