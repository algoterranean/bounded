from witness import *
# Small interface-only immediate terminal fixture permits full tuple encode
# + original independent parser, calibrating same wrapper serialization.
class Mini:
 START=()
 def __init__(self,sign):self.sign=sign
 def step(self,z,a,w,v):return self.sign,(w,v,1,1,1,0)
for sign in (YES,NO):
 W=Wrapper(Mini(sign));E=W.code();p=N.parse(E,2)
 assert p is not None and p[0]==W.q
 assert all(p[1][N.scan_index(z,a,(w,v))]==W.row(z,a,(w,v))for z,a,w,v in product(range(W.q),range(4),range(3),range(3)))
 n,sha=W.digest();assert n==len(E)and sha==hashlib.sha256(bytes(E)).hexdigest()
 print('actual serializer/parser small immediate interface',sign,W.q,len(E),sha,flush=True)
