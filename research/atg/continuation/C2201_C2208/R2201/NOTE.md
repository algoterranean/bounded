# R2201 — Paid-degree, fixed-prime triangle degeneration of a genuine canonical SAT/Q-history block

We transfer the actual lowest-weight slice from pinned GLN [StrassenDegeneration.lean](https://github.com/constantterm/gln/blob/9924a353b78b2920c20fdf585ae0e302d6206451/AbcConjecture/Foundations/Spectral/ChainRule/StrassenDegeneration.lean) (`val_lowest_le`, `sum_triWeight`, `res_unit_tri`) to the **actual marked formula, actual original Val and genuine physical Q packet** family of L2198. The new ingredient is to apply the complement gadget digitwise, rather than to a single exponentially large integer label. This keeps polynomial degeneration degree linear in actual label length, and ROOT2199 then removes factorial precision loss for every fixed prime. The result is a genuine local tensor-network width/cost improvement for the specified actual positive certificate family, not for arbitrary proof history or arbitrary ordinary PV refutations.

## 1. Real canonical history tensor, not just abstract sign labels

Fix a legal satisfiable κ_def-canonical core G with supplied genuine core witness α. For ℓ≥1 let s=(x,y), x,y∈{0,1}^ℓ. Use exactly L2198's marked canonical tag formula F_s: for each fresh tag bit a_i, append (a_i=s_i∨v=0) and (a_i=s_i∨v=1), then (a_1≠s_1∨v=0), with shared highest guard v. This forces s and v=0, leaves original G unchanged, and is fixed under κ_def, as L2198 proves. Set w_s=(α,s,0), with exact historical assignment marker. All F_s, w_s have ordinary polynomial length in explicit G,ℓ and all tags are distinct. Pick one fixed literal native always-YES program E with valid original marked unary degree word u (we use two degree bits in controls). On F_s replay its genuine deterministic finite terminal history, pack actual clock and full physical rows, and use w_s as the separate YES witness, giving the real G2012 complete packet Z_s. Since α is supplied, this operation is standard FP in actual input+tag size. E has one native execution step in controls, so ordinary actual original clock easily accepts; no artificial padded history or compact-degree conversion. The packets are distinct because the assignment field is distinct.

Consider the actual three-party selected block

    H(s,t,r) = Val(F_s,w_t) · Q(E,u,F_s,w_t,Z_r).

Actual Val is 1 iff s=t. For the actual Q, every Z_r contains exactly the separate YES assignment w_r, and original Q requires Val(F_s,w_r); so Q is 0 if s≠r independently of submitted challenge. For s=r the genuine complete packet passes for any challenge (YES branch). Therefore H is the exact unit diagonal on A={0,1}^{2ℓ}, dimension h=4^ℓ:

    H(s,t,r)=1 iff s=t=r.

**Important scope:** Q alone is not diagonal because a valid separate YES witness can accompany any submitted challenge. H uses the conjunction of actual challenge validity and actual Q, and its third leg labels complete actual receipts, not guessed truth flags. This is a selected certificate block at one fixed supplied positive core, not all genuine Q records of arbitrary inputs. No claim that the hypothetical ordinary PV learner queries this family or knows α. L2198 gives suitable residual subsets under PH noncollapse; §5 below handles any chosen subset as an external restriction, not uniform discovery.

## 2. Digitwise triangle with paid degeneration degree O(ℓ)

Three parties are formula F, assignment W, receipt Z. Give their triangle edges independent digit labels x,y,z respectively in {0,1}^ℓ, {0,1}^ℓ, {0,1,2}^ℓ, with each pair adjacent as (x,y), (y,z), (z,x). The ordinary unit wire tensor is 1 when shared edge labels agree and 0 otherwise: product of three ordinary identity wires. Dimensions are 2^ℓ,2^ℓ,3^ℓ; wire product is 12^ℓ (the edge whose label occurs in F and W is the y-wire, etc.; labels may be cyclically permuted).

At F use the label pair (x,y) to output the actual F_(x,y). At W the visible pair (y,z) determines x'=2−y−z **coordinatewise**, output w_(x',y) if each inferred digit in {0,1}, else zero. At Z the visible pair (z,x) determines y'=2−z−x, output Z_(x,y') if each inferred digit in {0,1}, else zero. Each nonzero local map is a single basis relabeling. Introduce polynomial parameter t, multiplying the local image by t^{w(a,b)} for its visible pair (a,b), where

    w(a,b)=Σ_i((2−a_i)²+2 a_i b_i).

On every wire-consistent term the product exponent is exactly

    8ℓ + Σ_i (x_i+y_i+z_i−2)².

This is GLN's square identity separately at every digit, not at a single huge numeric label. The exponent lies in [8ℓ,12ℓ] for **all** permitted edge assignments. At the minimum all digits satisfy x_i+y_i+z_i=2, so recovered x'=x, y'=y and all three output labels match. Conversely every output diagonal has exactly one such consistent edge tuple, z=2−x−y. Thus the coefficient at degree 8ℓ of the actual polynomial image is precisely H, over the integers, with no multiplicity or loss. (The degree is O(ℓ) despite exponentially many labels.) This remains true modulo p^s for every prime p and every s≥1, since all monomial maps have integral coefficients.

Each local map has a succinct uniform standard evaluator on **explicit represented labels** and edge words: check digit ranges and recovered bits, generate or compare actual tagged raw/assignment/packet, then calculate integer exponent by O(ℓ) low-bit arithmetic. Raw unary variable naming and literal packet fields paid by this polynomial label length. The degree here is the polynomial degeneration degree, distinct from the fixed original native clock degree mentioned in §1. We do not assert an archived bare-PV object proof of these local map compilers or an explicit polynomial-size materialization of the exponentially large triangle tensor.

## 3. Exact fixed-prime extraction with no precision loss

For N explicit copies, group each party's N labels and use the tensor power of the local maps. Every coefficient polynomial is divisible by t^{e}, e=8ℓN, and after division has degree at most M=4ℓN. Its constant coefficient is H^⊗N. Choose extension degree m≥1 minimal with p^m≥M+2 and use ROOT2199's monic unramified extension ring R of B=Z/p^sZ with m coordinates. Select M+1 nodes of pairwise distinct **nonzero** residue. Every selected t_j and every pair difference is a unit in R. Use Lagrange weights L_j(0) for degree M, and absorb t_j^(−e)L_j(0) into the last local map. Then no actual negative powers in the initial degeneration are needed, all weights belong to R, and coefficient recovery is exact at original p^s precision. This improves the naive degree 12ℓN extraction to 4ℓN+1 nodes by paying only inverse units, not dividing by p; it is not ordinary integer-node interpolation, which R2193 proved loses factorial precision.

Apply ROOT2199 grouped-leg descent to each three-party contraction: expand the first two grouped maps in m basis coordinates, push their basis scalars through the last with constant-coordinate projection. At most m² base-ring restrictions per evaluation give the exact base-ring identity by multilinearity. Therefore H^⊗N is a sum of at most

    K=(4ℓN+1)m²

actual local restrictions of the N-copy base wire triangle. This is polynomial in explicit ℓ,N, for fixed p; arithmetic descriptors use O(s log(ℓN+2)) bits per extension element, evaluate with polynomial cost in paid explicit data. No claim regarding succinct binary N or hidden arbitrary source histories. Physical native label construction and coefficient interpolation are distinct resource tasks.

## 4. Genuine wire cost advantage versus every two-edge three-party tree

Turn the above sum of K restrictions into a single triangle tensor network over B **without a separate global selector**. Add a branch index j∈[K] on all three edges; each local map is zero unless its two incident branch indices agree, and otherwise uses that branch's corresponding grouped base-ring map. Triangle connectivity forces all branch indices equal automatically; internal contraction sums each single branch exactly once. Thus the new actual triangle network on H^⊗N has edge dimensions bounded by K·2^{ℓN}, K·2^{ℓN}, K·3^{ℓN}, product ≤K³12^{ℓN}.

Compare every possible two-edge tree (star) with these same three parties, with arbitrary local tensors over B, exactly realizing this target. Reduce entries mod p: each leaf-versus-rest flattening of H^⊗N is a matrix of rank h^N because target is an actual unit diagonal, h=4^ℓ. Cutting the incident single edge of a leaf upper-bounds this rank by that edge dimension by the explicit contraction factorization. Hence both tree edges have dimension ≥h^N, so their product is ≥h^{2N}=16^{ℓN}. This lower bound does not assume any particular tree local maps, and remains valid even if the B-network has zero divisors because reduction gives a field realization. In fact every triangle realization obeys pairwise incident edge-dimension product≥h^N on each cut, so its total product≥h^{3N/2}=8^{ℓN}. The construction lies between this general three-cut lower bound and the strict tree lower bound. For fixed ℓ≥1, p, K=poly(N), so

    limsup_(N→∞) (1/N) log₂(product_triangle) ≤ ℓ log₂12 < 4ℓ,

while every tree costs ≥4ℓ per copy. Hence for all sufficiently large explicit N, *a genuine exact modular triangle network realizing the real Q/Val block has strictly smaller total wire dimension product than every two-edge tree*. This is a nontrivial logarithmic wire cost gap, not a claim the output matrix rank drops (it remains full), or that all tensor cost notions coincide. Root's extension descent and interpolation overhead are charged rather than omitted.

More generally use fixed B-digit alphabet x,y∈[0,b−1]^ℓ, z∈[0,2b−2]^ℓ, m₀=2(b−1) in the same quadratic weights, taking b=2^k for fixed k so tags are usual bits. Then label count h=b^{2ℓ}, triangle wire product [b²(2b−1)]^ℓ, tree lower b^{4ℓ}, gap polynomial-degree bound 4(b−1)²ℓN, and asymptotic exponent in h tends to 3/2 as fixed b→∞. This is a separate parameter choice for each fixed b, not a claim choosing b exponential in succinct size is free. Bitwise b=2 already guarantees exact saving with linear degree.

## 5. Residual blocks and limitations

For any subset S of the tag label set, restrict all three output legs to its corresponding actual raw/witness/receipt labels. This leaves the same degeneration, wire bound and no-precision-loss extraction, but dimension becomes |S|. For L2198's residual S with |S|>h/2 at infinitely many supplied positive cores under PH noncollapse, star lower bound is > (h/2)^{2N}. The b=2 cost comparison still holds for ℓ≥5, since 12^ℓ < 16^ℓ/4 and polynomial K overhead amortizes. (General comparison is |S|²>12^ℓ.) This means that tractable-region excision does not necessarily erase the attainable wire advantage. Choosing S or α remains external; one cannot treat an exponentially large residual list as free uniform advice. Restricting a supplied decidable region can be evaluated by its actual predicate, but selecting the SAT core/witness is not claimed FP.

The procedure does not imply that a hypothetical ordinary PV proof produces this triangle architecture or visits this all-crossed block. It gives an exact constructive low-cost architecture for a concrete genuine Q/Val family, but high rank of H is precisely compatible with substantial width cut lower bounds; applying GLN's modular half-identity obstruction to arbitrary ordinary proof decompositions still needs independent source-derived coverage/phase and width/height controls. Likewise negative or absent-success history counts are not made computable by the local relabelings. No conventional P vs NP independence claim.

## 6. Verification

Thirteen named Lean results (standard axioms, no sorryAx): signed square identity, sum of digitwise gaps, exact minimum iff all digits satisfy complement, both edge label recoveries, complement range and exact binary support degree 8..12. The ring interpolation and grouped-leg projection use ROOT2199's previously checked result; this role does not re-import external GLN. Python controls construct actual canonical tagged raw CNFs, original marked assignments and genuine physical original G2012/G2004 full YES packets, check actual Val and actual full Q, enumerate triangle edge tuples and exact lowest coefficient, then replay independent arithmetic in ROOT2199's exact finite extension implementation with nonzero nodes, reduced-degree interpolation and m² grouped-leg descent. All local artifacts only; no native object archive claim or GitHub push.

Finite replay counts: 168 actual canonical marked tag formulas/receipts, 17,472 historical Val and full Q checks, 3,768 exact edge tuples, maximum raw length 637 bits and complete Q packet 2,738 bits. 336 full-precision exponent checks, 1,680 grouped-leg expansion checks, 379 exact branch coherence tests; nine numerical tree/triangle comparisons find strict budget advantage at explicit N (e.g. ℓ=1,p=2,N=110). Finite controls do not test arbitrary inaccessible cores or exhaustively materialize amplified tensor arrays.
