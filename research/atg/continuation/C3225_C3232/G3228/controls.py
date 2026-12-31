from board3228 import *
from random import Random
rng=Random(3228)
roots=[(),((),),(((0,1),),),(((0,0),),((0,1),)),(((0,0),(0,1)),)]
roots += [tuple(tuple((rng.randrange(3),rng.randrange(2))for _ in range(rng.randrange(1,3)))for _ in range(rng.randrange(1,4)))for _ in range(12)]
roots=list(dict.fromkeys(roots))
board=[(f,*truth(f))for f in roots]
positives=[raw(f)for f,y,w in board if y]
good=trie_machine(positives)
for f,y,w in board:
 assert status(f,good,1)==y
assert from_board(board,good,1)is None
for rawword in [(),(0,),(1,),(0,1),(1,1,0),*positives]:
 E,q,rs=good;M=N.Machine(rawword,5,q,lambda s,a,w:rs[N.scan_index(s,a,w)])
 M.run(len(rawword)+2)
 assert M.s>=q and (M.s==q)==(rawword in positives)
print('actual hardwired board agreement',len(board),'positive rows',len(positives),'total positive bits',sum(map(len,positives)),'states',good[1],'actual code bits',len(good[0]),flush=True)
# Board covering finite roster of incorrect candidates; each positive subset
# trie misses at least one actual YES row, constants give both sign directions.
eps=[const_machine(1,True),const_machine(1,False),const_machine(20,False)]
eps += [trie_machine(positives[:i])for i in range(len(positives))]
checks={x:0 for x in ('timeout','leaf','split')}
for ep in eps:
 for shift in range(len(board)):
  B=board[shift:]+board[:shift]
  z=from_board(B,ep,1);assert z is not None and checked(z,ep,1)
  checks[z[0]]+=1
print('actual board-selected checked local faults',checks,'candidate machines',len(eps),flush=True)
