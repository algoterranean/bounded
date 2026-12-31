from indexed_kernel import *
q=1
# All source rows identical: direct ordinal provenance is indispensable.
E=N.serialize([N.Row(q,(0,)*11)for _ in range(972)],q,5)
K=IndexedKernel(E)
for i in range(core_count(q)):
    assert K.encode_core(K.decode_core(i))==i
print('complete rectangular inverse with duplicate source rows',core_count(q))
