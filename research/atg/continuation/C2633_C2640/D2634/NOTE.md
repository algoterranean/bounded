# C2634 — paid dense-block inverse for a restricted adaptive KPT source

## Goal and precise limitation

A finite Herbrand/KPT counterexample to a putative proof of the fixed
D2626 non-surjectivity statement must answer every proposed target
with a *real* code in the circuit domain, even as subsequent proposals
depend on the concrete old replies. Merely finding a missing target
or bounding its rank does not answer the strategy. Here we provide
an explicit inversion method for a new source class allowing dense
history-dependent corrections in blocks scattered over the entire
truth-table prefix. No assumption about P vs NP is used. The method
does not normalize arbitrary PV proof terms to this source class,
and is not a proof of 5.3. It is complementary to the earlier
low-degree/sparse truth-table obstructions.

## Actual shared dictionary compiler

Let N input vertices and prefix length M=2^ell with ell≤N, and let
the packed NAND circuit budget be G (D2626). Fix q≤ell and b≤q.
A correction is an arbitrary 2^q-bit pattern V on any aligned block
of M/2^q blocks (index h), and is zero outside. It may have arbitrarily
many ones, and the chosen block and every bit can depend on actual
prior code descriptions. Write L=2^b, H=2^(q-b), U=2^L. Interpret
the q low input bits as low b bits and high q-b bits. For each
of the H high assignments the desired row block has an arbitrary
L-bit pattern ID; the list of these H IDs is the actual pattern V.

Compile using true earlier-wire references only:

1. Build NOT of each of ell input bits and two NAND constants.
2. Build complete low/high minterm trees with shared prefixes.
   Each child adds one 2-NAND AND, so costs exactly 4(L−1)
   and 4(H−1) NAND gates, respectively. Tree order uses numeric
   little-endian assignments.
3. Build all U distinct low-pattern functions as ORs of low minterms,
   in increasing mask order. Mask 0 reuses zero; each other mask
   takes its predecessor with lowest set bit removed and ORs the
   corresponding minterm, paying three NAND gates. This is actual
   common-DAG dictionary sharing, not a multiplexer oracle.
4. For each of H high minterms, AND it with the chosen dictionary
   function, then OR into the output (5 NAND gates per high row).
   Exactly one high minterm is true, hence the output on each
   low input is the specified dictionary entry.
5. AND the ell−q remaining address literals to select the chosen
   block h (2 NAND gates per high-bit literal), independent of location.

The exact correction cost is
 C=ell+2+4(L−1)+4(H−1)+3(U−1)+5H+2(ell−q).
This is ≤3ell+2+4L+9H+3U. For q≥4 choose
b=floor(log₂(q/2)); then q/4<L≤q/2, H<4·2^q/q and U≤2^(q/2).
Thus C≤3ell+2+2q+36·2^q/q+3·2^(q/2).
For usual G=N^k and ell=(k+1)log₂ N, and any fixed turn count R,
take q=floor(log₂ G)+floor(log₂ log₂ G)−K with a sufficiently large
fixed K depending on R. For large N this pays C+4≤G/(2R),
with 2^q=Theta(G log G). The map allows arbitrary dense tables of
that length, not merely few ones; actual Python compilation is
polynomial in physically paid parameters at these choices.
The bound is arithmetic; the giant q=32 and q=40 ledger entries
are numeric calculations only, not attempts to allocate such circuits.

## Adaptive source-specific KPT obstruction

Suppose a fixed R-round deterministic strategy starts at an
explicit baseline small circuit (could have a dense full output,
e.g. all ones), and, on the reached transcript of actual reply codes,
each next target equals the table of any earlier compact circuit
(including baseline) XOR an arbitrary aligned-block correction.
There is no restriction on how the strategy computes its proposed
table or chooses the earlier circuit/block; the hypothesis is about
the reached actual differences. Compare the paid target with stored
earlier tables and find such a block (polynomial in M); construct
the exact correction as above and append four NAND XOR gates to
the earlier compact circuit. Reuse same N input indices, append
fresh actual earlier references. Each compact circuit is at most
base+R(C+4) gates. If base+R(C+4)+2≤G, every reply can be padded
to exactly G with the known 2/3-NAND identity blocks; keep compact
circuits separately so padding is never charged twice. Encode every
parent pair at w=bitlength(N+G) as the literal D2626 packed
description. The output on all first M assignments equals the
proposed target. This produces an actual finite transcript all
of whose proposed outputs have preimages. Consequently no
bounded-round KPT source satisfying this reached-residual property
can win for the stated generator at such a paid size. No general
KPT/PV witness normalization is assumed or demonstrated.

## Evidence and honest scope

SharedSelect2634.lean proves actual finite rows for NAND/NOT/AND/OR/XOR
and immutable earlier wire values, exact one-hot high-address
dictionary selection, and inductive cumulative padding budget.
compiler.py creates the actual concrete topological gate records,
packs the historical field format, and independently evaluates
the resulting packed numeric source. controls.py tests 134
arbitrary aligned-block patterns, 4,384 physical row computations;
then four actual-code-dependent adaptive rounds from a dense
baseline, 258 paid gates / 256 final compact, all 256 additional
rows checked (4,640 physical total). These finite tests use small
calibration parameters rather than pretend the asymptotic gate cap
is small. The compiler is executable, but its full internal
L_PV proof/iteration, and arbitrary source coverage, remain open.

Packing2634.lean additionally checks the literal numeric parent
field layout (same wireIndex arithmetic as D2626): all references
fit 2^w, both decoded parent positions exactly match every source
row, and the full numeric code is below 2^(2G w). This standalone
codec result uses no surrogate rank argument. Integration of the
entire block builder into the historical formed Code syntax is
not yet checked; the mathematical algorithm and actual Python
packed code are independent evidence, while row semantics,
selection, packing and cost sublemmas are Lean checked.

11 principal printed Lean audits total (9 SharedSelect, 2 Packing),
compiled under Lean 4.26.0, permissible standard axioms only;
no sorryAx. No new independence or bare PV proof claim. No push.
