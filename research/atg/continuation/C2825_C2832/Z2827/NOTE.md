# Z2827: Native arbitrary-split mixed-field PC tree

TreePC2827 and TreeCost2827 use historical raw CNF syntax, actual native
RawParser and exact restriction theorem from Z2819. Given any original
variable index i, a satisfying witness has an actual marked restriction
witness on one branch. Leaf wire true::ConePack[p,z] contains a binary prime
word and entire sparse leaf certificate. Split false::ConePack[1^i,left,right]
queries arbitrary original variable i, checks both child restrictions,
rejects out-of-range original index and noncanonical malformed encoding.
Fuel k enforces depth ≤k. Repeated index allowed, no extensions. The exact
wrapper accepts iff the decoded actual tree satisfies the recursive
checker; soundness from sound accepted field checker and completeness from
PC2, with no separate fallback tag necessary. Exact size:
leaf 2*(|p|+|z|)+6; split 2*(i+|left|+|right|)+8.
Tree cost i+4+costL+costR or |p|+|z|+3 is bounded by actual wire length
and the wire length ≤2^(k+1)*cost. Same word works at larger depth.
All 12 printed checks passed, no sorryAx.

Prime validation and sparse PC leaf checker are explicit interfaces,
not mechanically instantiated in these modules. External polynomial bit
complexity instantiation uses canonical binary p≥2 and deterministic
AKS (Agrawal–Kayal–Saxena, Annals 160 2004,
https://annals.math.princeton.edu/2004/160-2/p12). Instructions check
canonical residues, sorted explicit monomial vectors, Boolean/initial
axioms, linear combinations, multiplication by original variable, final
nonzero constant. Normalize repeated literals, skip tautological clauses.
When verifying an initial clause polynomial, compare expected number of
nonzero terms 2^r where r counts factors (1-x), with actual supplied
sparse length BEFORE expansion; enumerate only if certificate pays that
size. This avoids exponential work on wide clauses. For fixed depth k
verification has ≤2^(k+1)-1 nodes and polynomial time in raw F and wire
length, uniformly across binary primes. No efficient proof search claim.
G2828 separately verified actual k=2 sparse PC records and literal
restriction controls. Soundness and completeness in the normal standard
complexity sense follow from the known standard leaf PC proof calculus.

Uniform constants: IPS TR97-042 Theorem 5.2 (printed p.9, PDF index8),
https://eccc.weizmann.ac.il/report/1997/042/download/ gives degree at most
O(d+sqrt(n log M)) from a degree-d initial system in n variables with
M nonzero monomials in a PC refutation. Its proof starts
b=max(d,ceil(sqrt(n ln M))); field-independent restriction and Boolean
case glue (Lemma5.1). BGIP Cor21 degree uses p, max degree and expansion
only, extend field for primitive root if necessary. BGIP Cor22 explicitly
uses size-degree. Thus uniform exponential sparse monomial bound over
all wrong-prime fields, not just each fixed field separately. Gauge
bit flips preserve degree, not necessarily sparse size; lower degree
bound on residual first, then size-degree there, and restriction of
original leaf by Boolean constants does not increase monomial count.
https://mathweb.ucsd.edu/~sbuss/ResearchWeb/lineargaps/journalfinal.pdf

Prior art: Berkholz–Grohe 2016 Theorem6.1 proof pp17–18 explicitly uses
2-extended Z2×Z3-CSP root selector (1,0)/(0,1) and restrictions to
opposite prime Tseitin; hence no new base all-field hardness or charge
selector. https://arxiv.org/pdf/1607.04287
Lichter–Pago ICALP2025 further related CSP boundary:
https://drops.dagstuhl.de/entities/document/10.4230/LIPIcs.ICALP.2025.166
Li Order of Clause Exchange in Polynomial Calculus Def2.1
https://hexagonmath.org/2612.09261v1 (Hexagon, not arXiv) counts
exchange batches with unbounded query depth; proposed hierarchy limits
original-variable split depth with no exchange/extension clauses.
This is a specific distinction, not novelty proof. BGIP §8 already
discusses squarefree composite rings. A nonzero final constant over
squarefree Z_m has a nonzero prime projection; all proof lines project
without increasing monomial count, with optional final scaling to 1.
This does not cover nonsquarefree nilpotents.

ROOT2823/G2828 adjacent-depth argument gives higher-depth poly proofs,
lower-depth exp(Ω(N)) proof bound, choose N_m so lower proof exceeds
base_m^m with base_m covering both higher proof and raw formula.
Z2803 full polynomial length cut then retains higher-depth certificate
but no lower-depth certificate; by actual standard completeness,
ordinary ∀F,z(M_(k+1)(F,z)→∃w M_k(F,w)) true standard and independent
of true universal-bounded LPV and sound subtheories. All smaller depth
certificates absent via monotonicity. This is an external mathematical
transfer using previously checked length cut. No claim of fully Lean
BGIP/IPS or actual PA/P vs NP independence.
