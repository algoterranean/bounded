# Independent third-pass review (Cycle1019)

Prior frozen snapshots REVIEW.md and REVIEW_NEXT.md remain unchanged.

## Literal proof calculus and canonical V0

New modules TwoSortedProof, V0Syntax, CanonicalV0Proof, authored by this
auditor (not independently reviewed by self). Exact pinned clean
compilation of all 35 theorem declarations and all dependency prints,
see V0_PROOF_STATUS.md. Actual model construction in CanonicalStrings
belongs to source350. Its separate initial-cut axiom list and this
auditor's independently transcribed actual 2-BASIC list definitionally
agree (kernel reflexivity, no axiom). Its canonical bounded-comprehension
theorem supplies the exact premise of V0Syntax; the actual canonical cut
therefore satisfies all literal basic axioms and comprehension
instances in the genuine two-sorted natural deduction calculus. Finite
axiom support and monotone union theoremhood proved on the actual
derivation syntax. Scope: full old-language exact syntax/model/core
calculus, not actual target sentence separation; no mechanized LK proof
encoding equivalence or TV0/PV1 axioms.

## G1019 actual rank-one stability (separate paper-level PASS)

Actual signed symmetric W with unit diagonal and vanishing 2×2 minors
has h_i=W_i0 and W_ij=h_i h_j by pivot relation and symmetry. No choice
of field rank decomposition; equivalent factor and coordinate-only
forms have polynomial size. The exact local potential difference is
−2 h_i Σ_j A_ij h_j. Thus local maximum equals the displayed nonnegative
row inequalities, standard finite totality, no unbounded sign choice
needed in witness description. At most five signed binary terms per
row is constant-many standard additions/comparisons; explicit optional
signed carry rows give actual checkable bounded records.

The directed reference-copy and gate DAG has parent edges given weights
Q(v)=8^(D−L(v)) with coefficients ±1; all child contributions sum ≤Q(v)/4
because there are at most two children and strictly later integer levels.
An incoming threshold is sum of one or three sign terms, odd and never
zero. Thus strict domination forces every gate's output relative to the
global root sign in all stable solutions, including negated input clamps,
one/three-input NOT/copy/AND/OR and private bias copies. Reference root
has only lock and ≤2 children; its partner only lock; h_a'=h_a is forced,
reference root then stable. Binary operands distinct, separate copies
for multiple uses, each gate degree ≤3+2, all edges symmetric, no loops.
Conversely evaluate DAG by levels with either root sign and all local
stability inequalities hold strictly; exactly two complementary spins
and one rank-one W, no alternative easy output.

For each fixed residue prime q, balanced constant-size combine gadgets
and private-copy trees have O(log N) depth, O_q(N) vertices; integer
weights polynomial in N, literal unary bound and dense/sparse matrix
support polynomial. Nonuniform input map has only variable clamp signs
and fixed metadata, so ordinary AC0 wiring. All correct outputs expose
the full q-residue vector. In a separate fixed ambient prime p≠q named
term hull, finite candidate parallel check and first-valid projection
contradicts the previously proved distinct-characteristic bound.
Uniform omission over finite term lists, full genuine polynomial-sized
witness check and compactness applies to exact proper fixed-prime
classes with their indicated grants, not unrestricted unbounded
modular/threshold gates or TV0. Standard truth excludes proof negation.
This is genuinely balanced witness separation, not a flat-field
exponential-output argument; its model application is still prose.

Unary supplied magnitude B0 bounds the potential range ≤10mB0,
strict-improvement trajectory polynomial and bounded evaluation
proof at PV1/TV0 using standard FP machinery; this is not a new
formalization of PIND. Binary variant weighted FLIP Max-Cut (put
A=-w), degree-five actual standard Elsässer–Tscheuschner PLS-complete
instance; arbitrary signed variant PLS upper with binary bounded
objective. Ordinary T2^1 minimum of bounded Σ1^b feasible-cost
predicate is a standard PLS proof route. Fixed totality at PV1/TV0/S2^1
would give FP solver by their respective polynomial witness theorem;
conditional two-sided independence only under PLS not contained in FP,
not P≠NP-only. No claim PLS=FP gives provability. Earlier local-MaxCut
gadget complexity is prior work, not independently novel. Independently
reran rank_one_stability1019.py: PASS 63 network controls, 4096 exhaustive
states, 87 exact energy differences, 55 greedy traces, 216 genuine
fixed-prime residue circuit outputs.

## L1019 finite fiber types (separate paper-level PASS)

For fixed current z and full original U projection, each fixed true
finite P-test conjunction T leaves actual count c_T positive U-largely.
If bounded ambient count K, each c_T is exactly some standard k_T≤K
U-largely. Choose a single finite T0 with attained minimum k. Further
current true S cannot strictly decrease count; equality of finite
nested sets forces every R∧T0 witness satisfies S U-largely. The NP
bad projection (exists valid restricted core violating S) is thus
ambient-negative full U, and ANGC yields actual old P guard excluding
it on all standard inputs. Only one guard S at a time claimed, no
globally unambiguous enumeration or effective T0. This is why full U
rather than merely P-type is essential.

For OLD positive F, actual represented verifier success h(x,z) is
one true P test; every extracted B_* witness then verifies F on
derived old guard, giving actual old B_*→F. Conversely represented B_*
supplies all lower degrees. So old positivity ideal exactly principal
↓B_*, already without cofinality. In anchor-cofinal extension each
old negative F has a genuine F→A transformer under new true P guard;
same projection argument makes F∨B_*→A valid old, hence principal
ideal maximal avoiding A. Complete original list may reduce to A;
the new finite restriction avoids relying on it.

Converse uses actual restricted principal B_T, and count K guard
from ANGC. Relative cutoff choose maximal represented r-list degree
in ↓B_T, with next outside. L1014 then gives cofinal extension by actual
r-tuple protecting A; L957 with ANGC retains full U. First member is
actual R-valid; reverse old B_T→B_T^[r] exists because degrees equivalent,
so from single first member compute another represented r-list. If
distinct from original they have ≥r+1 distinct real cores; relative
collision outside ideal would solve A, contradiction. Thus actual
recovery of represented tuple and equality of hulls, full cofinal
single-core extension. The complete ambient list is not required.

Unbounded-count variant uses external ultraproduct total order, not
internal least count. If old positivity ideal nonprincipal, for each
finite restriction T pick represented F outside ↓B_T, add true actual
success test S. B_{T∧S} is strictly larger actual degree, still positive.
Equal count on U would ANGC-exclude violations and produce old reverse
reduction, impossible; therefore ambient count class strictly decreases.
Removed slices nonempty U-largely and pairwise disjoint. This does not
need cofinality and does not claim EFFECTIVE descent or impossible
infinite nonstandard count descent. No principal ideal existence or
full-U ANGC from P≠NP. The Lean fiber module is a finite counting kernel,
not the actual old-U guard or cofinal argument.

## Owner formalizations, final independent verification

- **Paper I (153):** final dfee3981b703981f7b74d7ccd23a119ab66e36dff630273e7eb3b5044833eb55.
  Actual dimension-indexed contiguous codec concatenates the verified
  rank and chronological fields, physical marker, and rejects missing or
  trailing bits with shape exactness. Proven fixed size ceiling
  21*(|E|+|F|+T+4)^2 for every checked packed word, including invalid
  usable-header normalization. Valid actual parsed-machine projection
  uses existing prefix rows and takes only used tape-cell horizon,
  preserving actual scanned instruction by true elapsed head bound.
  Extension pads every prior tape by one blank new cell and appends
  exactly one actual next configuration; no invented chronology.
  Packed clock local rectangle and marker exact; positive b,τ equivalence
  to ordinary power, while actual conventional eligible degree d≥1
  and b=n+2 are external to this standalone clock checker. Actual paper
  Term conjunction, exact bounded-number translation and prefix CNF
  witness transformations remain outstanding. This is a real new
  trace encoding/result, not V0 unrestricted trajectory totality.
- **Paper II (113):** final cca35a2d77ab3f408facd6e9a85e4cabe1ed7df42986246c00ad67a7b2354826.
  Actual selector CNF obtains fresh unary name max(width)+1, guards each
  branch positively/negatively, adds tautology to fix fresh width.
  Branch witness extract by truncation to the actual verified branch,
  inject by padding plus selector bit. Variable-size family with
  unsatisfiable empty base, actual supplied witness projected by testing
  first verifying truncated branch (not asking semantic SAT), returns
  actual finite index and assignment. Exact executable marked verifier
  correspondence and cubic physical word bound in sum of actual input
  lengths. Separate pinned compilation all113 axioms reports clean.
  No elapsed-time/compiler or FP representation theorem; full-U
  construction and model LCC/TotalDec bridge remain open.
- **Paper III native companion (58):** final 940f9d81e0ec8f56d2ad4b5b4ae899afb5661bfde9a080e1c0afbe6f709e86ce.
  Literal table generation q=12288 control states, exactly 36q rows,
  14-bit destination and six 2-bit action fields, table lookup and all
  fields decoded at exact actual offsets. Physical ternary tape roles,
  true blank origins, clipped moves and native input/wall transitions,
  command decoder checkpoint after 1+96N rows for actual raw command
  prefix and arbitrary host tail. The supplied-history lemma applies to
  an arbitrary history satisfying every actual step recurrence, not just
  to an invented canonical run. Separate final source compile against
  checked PaperIIITrace import all58 reports clean. Exact correspondence
  to PaperI packed checker and bounded old-language interpretation still
  unproved, as is arbitrary unrolled E compiler and circuit omission.
- **Canonical model:** CanonicalStrings36 plus BoundedCanonicalTransfer4.
  Trim preserves all actual raw bits and removes trailing empty extent,
  retains canonical lists and nonincreases length; genuine quotient
  canonical submodel, ambient/cut bit/length/extent properties, bounded
  comprehension witnessed by trim of actual coordinate lists.
  All literal B1–B12 and L1/L2/SE plus bounded-comp scheme verified
  (canonicalCut_V0_semantic). Transfer module supplies preservation of
  scoped pure bounded-number matrices with canonical string valuation,
  not arbitrary string existential absoluteness. Exact proof-calculus
  instantiation checked separately above. No assumption that this
  initial cut models proper arbitrary circuit term-hull grants.
- **RankOneStability19:** exact ordinary finite local-maximum existence
  by finite maximum, actual sign rank-one factor matrix equivalence,
  signed ordered-sum energy flip identity, AND/OR threshold signs and
  strict domination margin. This is a genuine standard finite
  geometric/local-stability kernel, not a mechanized PLS classification
  or weak-theory separation. FiberTypeRestriction4: actual finite
  minimum/pointwise pruning arithmetic only, not full-U ANGC model.
  Both compiled as part of full suite.

### Final compilation and counts

`verify_thirdpass.sh` independently compiled all 21 suite modules with
fresh temporary imports and exact pinned Lean/Mathlib, **exit 0**.
All 577 printed dependency reports had only normal Lean foundations
or none; no warnings/errors/sorryAx. Some supporting files print public
exports only and separately give full owner axiom logs; counts here
are declarations, not #print lines. The sole code source changed while
the suite was running was PaperIIINative, promptly frozen before or
during its compiler stage; independent explicit replay against its
final hash passed all 58 dependency reports. The final verification
log includes that replay and all 21 frozen source SHA256 lines.
Optional draft PowerCut.lean arose during this run and is excluded
from these counts and claims unless separately verified.

**617 theorem declarations** in the 21 verified modules:
431 paper-related (Paper I 153, Paper II 113, Paper III 57+48+2+58=165);
132 shared semantics/model (TwoSortedSemantics9, NamedHull7,
MathlibSmoke2, NonstandardArithmetic18, NonstandardStrings21,
CanonicalStrings36, BoundedCanonicalTransfer4, TwoSortedProof26,
V0Syntax5, CanonicalV0Proof4); 54 post-paper research kernels
(AnchorCollision4, UniqueCoverIdeal5, BilinearPath22,
FiberTypeRestriction4, RankOneStability19). Exact all-source SHA
and compilation output: THIRD_PASS_AUDIT.txt SHA
075fbaf7de245c0f7e818d38a1e5951145a78e3c29ac452290cd50e9f07b59cb.
No actual custom axiom or admitted declaration (one lexical pattern
match "axiom of abstract deductive closure" in an English comment).
A theorem declaration count is not a count of independent full
manuscript-level theorems.

### Optional literal exponent-record nonproof, independently verified

PowerCut and PowerCutProof extend the frozen 21-module suite by eight
theorem declarations in two modules. Both independently compiled with
the pinned Mathlib and fresh canonical/proof imports, exit zero, all
eight axiom reports normal foundations only. PowerCut's literal pure
bounded matrix uses a table of values ≤m with row stride m+1; initial
mark at value1, and for each represented row mark, next row has mark at
b*v. For indices i<n correct de Bruijn binders extract actual m,n,b.
An ambient coordinate induction proves b^n≤m; no uniqueness or extra
table constraints needed. Standard witness sets m=b^n, literal row bits
then canonical trimming. In the genuine canonical polynomial cut choose
both b,n=[i+2]. A supplied m,X would via actual bounded Łoś give
[i↦(i+2)^(i+2)]≤m, impossible in this initial polynomial cut.

PowerCutProof glues that result to actual **closed** FullFormula
∀b∀n (1≤b → ∃m∃X powerCheck). Literal scope of matrix 3 number/1
string free vars proved, quantifier valuation correspondence uses
formula_local. Standard raw-list semantic truth with a genuine
canonical witness proved. Actual canonical cut falsifies the sentence;
power_sentence_unprovable now takes **no premises**, constructs an
actual empty canonical valuation and applies the independently checked
V0 calculus soundness. This is an end-to-end kernel proof of ONE
specific standard-true exponent-record sentence's nonprovability in
the literal V0 calculus. It is not the full Paper I exponent reversal
or a conventional P≠NP/SAT independence result. The standard canonical
model's complete 2-BASIC+COMP satisfaction is not yet linked to the
positive standard truth in this module, so we do not claim kernel
two-sided independence. No assertion that this formula is identical to
all unary EXP formulations or mechanically equivalent LK encodings.

Counts including verified optional modules: **625 theorem declarations**
(431 manuscript-core, 132 shared previously verified, 54 research,
and 8 optional concrete exponent-record results). Exact optional hashes
and separate replay appended to THIRD_PASS_AUDIT.txt. Its final hash
supersedes the 21-module-only hash recorded above.
