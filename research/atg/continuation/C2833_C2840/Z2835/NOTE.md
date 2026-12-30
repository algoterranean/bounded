# Z2835: exact native variable-count logarithmic-depth verifier and cut

LogDepth2835 defines actual uniqueNames list over the native raw CNF literal
IDs, with no reliance on the width (=max index+1). Every name appears
iff some literal occurrence names it, names are nodup, and cardinality at
most literal occurrences. The implemented dedup recursion scans tail,
quadratic polynomial time, valid for sparse unary raw IDs. The cap is
Nat.log2(max 1 (varCount f)); minus cap is truncated subtraction by 1.
The capChecker uses actual RawParser and TreePC2827 proof format, with
additional supportTree validation of every query against the ORIGINAL
variable name set (not progressively restricted set), so a hole in
numbering is rejected instead of treated as an original variable. Exact
soundness, completeness given ordinary accepted leaf checker interfaces,
depth and support extraction, and same-word monotonicity verified.
No SAT solver or actual polynomial calculus leaf soundness assumed
from geometry; deterministic binary primality and explicit sparse PC
implementation are external classical instantiations as in Z2827.
A malformed raw formula/tree is rejected by the literal parser.
A valid PC2 leaf at depth0 supplies ordinary completeness. For k=log V
there are ≤2^(k+1)-1≤2 max(1,V)-1 nodes, nesting factor ≤2^(k+1);
thus both encoding and decoding/checking still polynomial, not merely
for fixed k. Proof size explicitly counts all leaf PC records and field
bits. Branch query original names encoded unary, bounded by raw width
and at most original raw length; no extension or learned clauses.
For arbitrary wide clauses, require initial product's explicit promised
term count before expansion, as in Z2827. This is a conventional
polynomial-time verifier, not efficient proof search.

CapArithmetic2835 verifies exact distinct count using any nodup list
with precisely the same raw literal-name membership, then exact caps
from 2^k ≤ V < 2^(k+1), and ROOT2831's arithmetic with V=C*2^m+m+b,
2^b≤C<2^(b+1) and m+b<2^m. The count premise remains external explicit
addressed-family combinatorics: r fixed even regular degree, p2 one bit
per undirected edge, p3 six bits per undirected edge (three each
direction), private total 7rn/2, plus m+b distinct selector bits.
All these variables occur in raw constraints, no selector auxiliaries.
G2836 handles addressed CNF controls and exact support. Verifier cap
therefore matches k by actual original support, not raw length or
maximum index. LogCut2835 verifies exact higher-cap proof presence and
lower-cap absence in the same actual full polynomial length cut under
coordinate lower bound and size cut assumptions. Furthermore all
smaller pointwise cap functions, even varying with coordinate, fail in
that same cut. Historical LengthCut2803 dependency replay separately
checked; transfer consequence invokes earlier full-cut model theorem to
retain all true universal-bounded LPV. Standard completeness makes
ordinary transfer true, absence in this model makes it unprovable;
negation false in standard model. No P vs NP independence or PA claim.

ROOT2839 improvement: after e exposed edge deletions, remove residual
sets S of size ≤ half current vertices with boundary < h|S|/2.
For union R removed, original boundary ≤e+h|R|/2 (each original
nondeleted edge crossing final R counted during its removal); while
|R|≤n/2, expansion gives h|R|≤2e. First crossing R'=R∪S has
2|R'|≤n+|R|, so h|R'|≤hn/2+e. Original expansion on complement gives
2h(n-|R'|)≤2e+h|R'|, so h|R'|≥(2hn−2e)/3. Contradiction whenever
hn>10e; this exact integer arithmetic is Lean-checked pruning_no_cross.
Pruning terminates because each S nonempty; resulting induced
residual core >n/2 retains expansion ≥h/2, removes ≤2e/h vertices.
For multiplicity B=2^b and h≥2(b+1), if e<h/2 no discarded vertices
(integer). Else e≥b+1 and 2^e/B≥2*2^(e-b-1)>e/(b+1)≥2e/h.
At least 2^e compatible opposite-prime addresses and therefore more
than 2e/h candidate roots, so a nonzero charge root in core exists
even with arbitrary original-variable tests. Set crossing/outside
edges zero, outside charges zero, all inactive variables zero. Actual
root charge remains one in expanding core; wrong-prime BGIP weighted
degree Ω(n) uniformly field, IPS size-degree gives exp(Ω(n)) leaf
monomials at k=O(log n), improvement over exp(Ω(n/log² n)).
Whole graph argument and asymptotic transfer external, no claim
full Lean formalization of lower bound.

Prior-art scope Z2827 and ROOT2831: BGIP 2001 classical wrong-prime
Tseitin lower bound, IPS TR97-042 Thm5.2 field-uniform size degree,
https://eccc.weizmann.ac.il/report/1997/042/download/ .
Berkholz-Grohe 2016 Theorem6.1 actual Z2×Z3 selector and all-prime
hardness already known https://arxiv.org/pdf/1607.04287 .
Li Order of Clause Exchange in Polynomial Calculus
https://hexagonmath.org/2612.09261v1 recent Hexagon preprint Def2.1
counts exchange batches with unbounded query depth, unlike here
original-variable query cap and no clause exchange. No claimed
novelty for base selector/all-field hard family; specific logarithmic
depth vs depth-minus-one in this explicit proof system appears distinct
in reviewed sources, not exhaustive priority determination. No public
changes or commits.

## Sealed verification

24 fresh principal checks (11 LogDepth, 6 CapArithmetic, 2 LogCut,
5 Controls), all clean ordinary axioms, zero sorryAx; separately
four historical LengthCut2803 dependency prints clean.
Controls are literal sparse-name CNF count=4 width=14 and caps=2,1:
actual depth-two wire accepted by Mlog, rejected by MlogMinus,
depth-one accepted by MlogMinus, hole i=1 rejected by Mlog despite
width14. Leaf checker in these controls only validates a literal
empty clause plus fixed payload, deliberately not PC leaf claim;
G2836 tests actual PC proofs. Replay historical LengthCut2803 source
once into local directory or restore exact dependency object, then
replay.sh LogDepth2835 CapArithmetic2835 LogCut2835 Controls2835.
