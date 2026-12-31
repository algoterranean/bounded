from project import *
raw=A.N.encode_formula([]);F=W.mark(raw)
inp=compact_sat_map(F,False);w=compact_sat_up(F,W.mark(()),False)
assert compact_verify_partial(inp,w,False)
assert not compact_verify_partial(inp,w,True)
assert not compact_verify_partial(inp,W.mark(()),False)
assert compact_sat_down(F,w,False)==W.mark(())
print('literal partial compact verifier accepts native witness, rejects growing guard and malformed certificate; projected Val',1,2,1)
