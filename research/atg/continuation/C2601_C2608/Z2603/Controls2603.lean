import LiteralScan2603
open LiteralScan2603
-- Authentic historical R2545 marked empty-clause proof fixture, little-endian bytes.
def actualP : Nat :=
  744053041513412520626332637457822566834892121946456477079930687541919095
#eval literalEF 96 actualP
#eval literalEF 96 (actualP % 2^238)
#eval satScan 96 0
#eval proofScan 96 3
#eval hard 96 3
#eval literalVal 1 0 0
#eval satScan 1 0
#eval hard 1 3
