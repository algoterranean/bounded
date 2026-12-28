from itertools import product
# exact selected conjunction ancestry fragment
seams=0
for n in range(1,9):
 for bits in product([0,1],repeat=n):
  vals=[int(all(bits[i:])) for i in range(n+1)]
  # vary first omitted recurrence, with all later recurrence links chosen
  for j in range(n):
   if all(bits[:j]):
    fake=vals[:];fake[:j+1]=[1]*(j+1)
    assert fake[0]==1
    assert all(fake[i]==bits[i]*fake[i+1] for i in range(n) if i!=j)
    seams+=1
# Actual native run fixture: constant YES, two live self-loop states,
# change one interior live state while preserving all legal endpoint data.
runs=0
for n in range(3,65):
 for j in range(2,n+1):
  # state row positions 0..n+2, final terminal 2.
  tr=[0]*(n+2)+[2]
  fake=tr[:];fake[j]=1
  bad=[i for i in range(n+2) if fake[i+1]!=(0 if i==0 else 2 if i==n+1 else fake[i])]
  assert bad==[j-1,j]
  assert fake[0]==0 and fake[-1]==2 and all(s<2 for s in fake[:-1])
  runs+=1
# Exact residues of native destination-field changes. Code marked integer
# encoding is little-endian by global list index; each destination field
# itself uses big-endian width. Common fields cancel from residues.
def rev_bits(x,w):
 return int(format(x,'0%db'%w)[::-1],2)
collisions=0
for qpow in range(1,5):
 mod=6**qpow;S=mod+1;w=(S+1).bit_length();rowlen=w+22
 # state1, binary symbol 1, all 243 work scans
 offsets=[S+1+(972+243+j)*rowlen for j in range(243)]
 factor=sum(pow(2,o,mod) for o in offsets)%mod
 seen={}
 for d in range(S):
  residue=rev_bits(d,w)*factor%mod
  if residue in seen:
   e=seen[residue]
   assert d!=e and (rev_bits(d,w)-rev_bits(e,w))*factor%mod==0
   # all variants unreachable because actual state0 self-loop
   collisions+=1;break
  seen[residue]=d
 else: raise AssertionError('pigeonhole failed')
print(seams,'partial recurrence seam controls;',runs,'native path-tamper controls;',collisions,'simultaneous native destination residue collisions')
