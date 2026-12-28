# ATG cycle 1145 — certified verifier-success span and ordered tensor architectures

## Scope

Priority: independence of the exact conventional D = P=NP native terminal-computation sentence in PV1 or stronger, under either truth scenario. Earlier C1139 gives a conditional meta-bridge from a proof of D to a proof of a fixed-degree SAT circuit upper bound; the exact textbook/native object-calculus link still needs full formal verification. C1144 excludes certified enumerable polynomial portfolios under EF lower bounds. This cycle replaces the need to enumerate candidate **codes or assignments** by a weaker geometric condition on whether their proposed assignments are **valid**. It identifies a concrete architecture that supplies the needed certificate, but does not establish that arbitrary proofs yield that architecture.

## 1. Diagonal verifier-success matrix

Let V(F,y) be the Boolean marked-CNF verifier, with encoding padded to a fixed polynomial-size challenge domain at length n. A hypothetical PV1 proof of the circuit upper bound yields, by Cook–Krajicek 2007 KPT witnessing, fixed r polynomial-time circuit-producing terms C_i(n, F_1,y_1,..., F_{i-1},y_{i-1}), with PV1 provably correct disjunction of r challenge responses. Substitute every challenge equal to (F,y). Write a_i(F,y) for the proposed assignment, and

    G_n(F,y) = OR_{i=1}^r V(F,a_i(F,y)).

Then EF has polynomial-size propositional proofs of

    V(F,y) -> G_n(F,y).                                 (1)

Also, in the standard model, G_n(F,y)=1 always implies F is satisfiable; if F is unsatisfiable, G_n(F,y)=0 for every y. The ordinary validity verifier provides the witnesses; no SAT oracle is used in G. Interpret G as a Boolean matrix over a fixed prime field F_p, rows = F, columns = y. This is the **success matrix**, not the one-hot output incidence matrix. It can have rank one even when an exponential number of distinct assignments are output (e.g. an identically true formula whose proposed output is its entire argument).

### Certified pivot theorem

Suppose for each n there are s(n) polynomially many actual column challenges z_j and polynomial-size F_p arithmetic/Boolean circuits lambda_j(y), and EF proofs of polynomial size of the bit-field identity

    G_n(F,y) = sum_j lambda_j(y) G_n(F,z_j)                 (2)

for all padded legal F,y. The data may be nonuniform and need not be feasibly discoverable. Then EF is polynomially bounded.

Proof: To prove a tautology A, construct a polynomial-size CNF F that is satisfiable iff not A (PV-feasible Tseitin reduction, ordinary marked grammar). Substitute F in (1) and (2). For this actual unsatisfiable F every G_n(F,z_j) is a constant false, and all constant computations have polynomial-size EF evaluations. Identity (2) reduces to G_n(F,y)=0; (1) now proves V(F,y)=0 symbolically. A feasible proof translation gives an EF proof of A, polynomial in the original length, the number and size of pivots, and the size of (2). Contradiction to EF non-polynomial-boundedness. This proof does not require certifying correctness of a named solver, finding pivot columns uniformly, identifying which candidate succeeded, or enumerating candidate code/assignment support. If the pivots are computably enumerable, they additionally give a witness-finding procedure: evaluate all a_i(F,z_j), verify, select the first success. A nonzero row of G has a nonzero pivot entry by (2).

Useful quantitative form: if one fixes a hypothetical proof and a polynomial bound on the sizes of its term evaluations, then the largest minimal EF proof size of tautologies at size n is bounded by a fixed polynomial in n, pivot data, and the EF proof size of (2) for the associated padded length. Hence EF-hardness forces either a superpolynomial success-span dimension or a superpolynomial certificate cost (along an appropriate sequence of lengths); bare semantic rank is insufficient.

### Ordinary rank and automatic coefficient circuits

If the standard matrix G_n has rank d, take d independent actual columns z_j and d rows F_i giving a nonsingular constant d-by-d pivot B. Then lambda(y)=B^{-1}(G(F_i,y))_i reconstructs the column. For d polynomial, lambda is computable by a polynomial-size circuit with nonuniform constants because G itself is feasible and p fixed. The reconstruction's **truth follows by elementary linear algebra**. A short EF proof of that truth does NOT follow merely from the rank. A concrete algebraic certification target is the bordered minor (Schur complement)

    det(B) * [G(F,y) - G(F,z)^T B^{-1} G(F_i,y)] = 0.

The determinant factor is a nonzero constant, so a certified symbolic vanishing identity gives (2) with polynomial overhead. This is not a claim that arbitrary determinant circuits have short EF proofs of their identities. For a fixed constant B, use its explicit inverse and the indicated Schur complement expression.

## 2. A syntactic architecture that supplies certificates without semantic rank proofs

Consider a fixed-width-in-length (width w(n)) arithmetic read-once oblivious branching program, abbreviated ROABP, over F_p. Each input variable is read once in a fixed order; each layer is a matrix A_j(b) depending on one Boolean bit b, with its two matrices constant in that layer. First consider all formula variables before all challenge variables:

    H(F,y) = u(F) A_1(y_1) ... A_m(y_m) b.

All entries are represented by constant-width field words. Assume polynomial-size program and that EF establishes H(F,y)=G_n(F,y) with polynomial overhead (e.g. a certified arithmetic implementation of the diagonal success computation). We prove that (2) then automatically has a polynomial-size EF proof.

Let W_{m+1}=span{b}. For j=m,...,1 form

    W_j = span(A_j(0)W_{j+1} union A_j(1)W_{j+1}).

Select a basis B_j of actual suffix-evaluation columns. This is possible inductively: B_{m+1} is empty if b=0, otherwise its single column is b; for earlier j use the at-most-2w candidate columns A_j(t) B_{j+1} and keep a basis. Keep their actual bit histories by prefixing t. This is an ordinary polynomial-time calculation in m,w and the program description; it does not enumerate exponentially many histories. Use Gaussian elimination over the fixed field. For each t select constant coordinate matrix L_j(t) satisfying

    A_j(t) B_{j+1} = B_j L_j(t).                           (3)

Each such equality can be checked by constant evaluation. For symbolic y define coordinates recursively

    c_{m+1} = (1) if b nonzero, otherwise empty;
    c_j = L_j(y_j)c_{j+1}.

A reverse induction on the **external layer index**, not an object-theory semantic span principle, proves

    A_j(y_j)...A_m(y_m)b = B_j c_j.

The proof uses (3) in the two Boolean cases of each bit and ordinary field distributivity. This can be expanded into polynomial-size EF with extension variables storing the matrix/vector entries: field truth tables are constant-size for fixed p, local products involve at most w terms, matrix rearrangements take polynomially many scalar algebra steps, and there are only m layers. In particular it remains valid when the suffix vectors span a proper subspace; no unproved assertion of semantic span containment is necessary. The basis columns B_1 have actual histories z_j, so multiply by u(F) to obtain (2) with at most w pivots.

**Ordered architecture obstruction.** If EF is not polynomially bounded, no hypothetical PV1 proof of the SAT circuit upper bound can have its diagonal success matrix G represented by a polynomial-width, polynomial-size, formula-first ROABP over any fixed F_p *with polynomial-size EF proofs of equivalence*. If the exact D bridge holds, this applies to a hypothetical proof of D. The obstruction is not a lower bound on all ROABPs computing arbitrary SAT-related functions, and the proof-equivalence requirement is essential.

## 3. Tensor-block extension: bounded alternation of formula and challenge variables

Allow a fixed ROABP variable order interleaving F and y in k maximal contiguous y-blocks. Pad widths to w. Each block's matrix product M_j(y^{(j)}) can be vectorized in a space of dimension w^2. Apply the argument of Section 2 to the left-multiplication linear operators acting on matrices, starting from identity at the end of the block. The block product has a certified basis of at most w^2 actual y-block histories, with coordinate circuits derived from local matrix equations.

The overall scalar program is multilinear in its k block matrices, with the F-blocks held fixed. Expand each block in its basis and distribute. Products of its basis coordinates give coefficients for the global reconstruction. Select the pivot challenge vectors by concatenating the independently chosen representative histories in the disjoint y-blocks. There are at most

    s <= (w^2)^k = w^(2k)

global pivots. This is a tensor-product expansion; all basis elements are actual histories and all local basis identities are constant-verifiable. The EF proof uses the explicit distributive expansion and polynomial-size extension sharing. Its size is polynomial in the program size, w, and w^(2k) (and the equivalence-proof size). Zero-dimensional block span makes the computed scalar identically zero and is handled by an empty sum.

It follows that the architecture obstruction applies even for mixed order whenever w^(2k) is polynomially bounded. In particular, constant k and polynomial width, or constant width and logarithmically many y-blocks, suffice. If the r individual success predicates have polynomial-width ROABPs in the same variable order, their fixed finite Boolean OR can be computed arithmetically as 1-product(1-S_i), taking direct sum/tensor product with polynomial width; equivalence must be certified. The aggregate G is the only function needed, regardless of individual output support.

## 4. Limits and explicit regression

The equality matrix G(F_x,y)=1 iff x=y, with F_x the unit CNF fixing every variable to x, has rank 2^m over every field. The evaluation relation is easy and can be implemented by a constant-width program with interleaved x_i,y_i order (store the current comparison bit and the all-matched flag), but any formula-first representation requires width >=2^m. Thus feasible computation and the diagonal implication V->G alone do not force low separation width. This is an example illustrating the architecture limitation, not a winning KPT proof of NP subset P/poly. Conversely, when a verified formula has arbitrarily many witnesses, G may have rank one while output support is exponential, so success rank is genuinely weaker than one-hot assignment support.

KPT output circuits can be arbitrary polynomial-time terms; no known theorem constrains their proof-induced variable order or certified equivalence to these ABPs. Semantic rank, a nonuniform representation, and provable representation must be kept distinct. This cycle supplies a **concrete certificate-generating architecture**, not the missing unrestricted extraction theorem. No P vs NP independence under bare P=NP or P!=NP is proved.

## 5. Verification and references

Lean 4.26.0 checked nine abstract logical/coordinate/Cartesian-product theorems in SuccessSpan.lean (no sorryAx). Python independently exercises the field-linear suffix construction and actual-history bases over F2, F3, F5; plus interleaved multiple-block tensor expansion. See controls.log for counts. Lean does not yet formalize the whole EF propositional proof compiler or source PV1 calculus. The mathematical EF proof size analysis above is at paper level.

Primary sources:
- Cook and Krajicek, Consequences of the provability of NP subset P/poly: https://www1.karlin.mff.cuni.cz/~krajicek/steve.pdf (Corollary 3.2 and circuit correctness).
- Pich and Santhanam, Towards P != NP from Extended Frege Lower Bounds: https://eccc.weizmann.ac.il/report/2023/199/ (related refuter-to-proof-complexity framework, not the present rank obstruction).
- Oliveira, Meta-Mathematics of Computational Complexity: https://arxiv.org/abs/2504.04416 (fixed solver and proof-complexity implications).
The rank/ROABP mathematics is classical; the candidate contribution is the application to the verifier-success matrix of the exact proof-witnessing route and certified tensor-block obstruction. This is not yet a literature-confirmed novelty claim.

## Next
Analyze whether KPT extraction can exploit local decomposition of computation traces to force a bounded-alternation success program; the equality regression shows size and feasibility are insufficient. If no credible structural extraction exists, pivot to the P!=NP branch's noninitial-model cofinal witness problem rather than accumulate more architecture variants. Continue until Patrick explicitly asks to pause.
