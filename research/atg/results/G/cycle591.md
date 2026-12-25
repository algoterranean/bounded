# G591 — Strategic endpoint reset: distinguish standard source geometry from proof-specific finite-model geometry

This is a mathematical targeting memo, not another finite source example. The original goal is

    P≠NP ⇒ PV₁ ⊬ L₂,

where L₂ is the original marked native SAT-search lower-bound totality sentence with all36 rows, true hidden origins, unread append-only output, arbitrary genuine verifying assignment, original inclusive Q(n)=(n+2)^2, and original verified witness predicate W. Under P≠NP standard truth and soundness then exclude a proof of ¬L₂, giving independence. Neither a changed lower bound nor a general claim about all proper subtheories of TV⁰ is substituted. This implication remains OPEN.

## 1. Exact barrier to standard evaluation geometry

PI199 associates to each fixed actual PV candidate refuter r and ordinary input width m an explicit Boolean Tseitin formula F_(r,m) whose solutions are precisely genuine standard marked code inputs of width≤m on which r fails the original checked W predicate (plus the actual gate valuation). Thus

    F_(r,m) has a Boolean point for some m
      iff r is not a true ordinary uniform polynomial-time refuter.

Passing from Boolean clauses to their literal squarefree polynomial equations over F2 preserves this equivalence exactly (each Boolean variable is constrained to be 0 or 1, and each clause falsity indicator is constrained to vanish). Projection, rank, affine covers, tensorization or polynomial-system solving of this **standard evaluation** formula may help obtain such a point, but cannot weaken what its existence means. Every ordinary FP routine admits a fixed PV implementation by the actual witnessing/compilation convention, so the proposal

    for every fixed PV candidate r construct a nonempty F_(r,m)
      by any such geometric method, for some ordinary m

is equivalent to the stronger semantic NoRef₂, not to bare PV₁ nonproof.

This is a rigorous strategic barrier: PI195 derives P≠NP AND ¬NoRef₂ from its explicit, very strong unproved exponentially secure linear-output OWF hypothesis. A proof of P≠NP⇒the above standard-point target would therefore refute that cryptographic hypothesis. We neither assert this hypothesis true nor claim a logical contradiction in proving NoRef₂. Rather, that is demonstrably a substantially stronger direction than the requested bare nonproof. PI199 also identifies why ordinary external EF proof printer/length obstructions can be blocked by external EF optimality hypotheses, while certified PV₁ correctness is a different question.

The source-profile geometry developed through D568, G575, G583, R582 and D584 certifies lower bounds only for explicitly represented profiles, affine atlas pieces and verified same-key observations. It has not shown that a prospective bare PV₁ proof of selector correctness must produce any specified bounded atlas or sparse feature representation. Nor does selecting genuine successes with large rank itself contradict W on the changed table: the fixed actual reply is to that changed table, and the old posttests can instead reveal a real representation escape. Without a proof-dependent reason that such an escape is impossible, the dichotomy stops short of the endpoint. More sharp finite chart examples do not supply this missing implication.

## 2. One exact proof-specific algebraic rank target that DOES suffice

Use PI203's **actual nested finite ground diagram stages C_N** for the direct-term bad type Ψ(c) (or the padded clock version with its independently proved translations). These are the literal CNFs retaining universal PV axiom instances, equality and function/relation congruences, all actual included no-witness roots, Valid(c), and stable Tseitin gates. In particular variables record the symbolic one-generator partial-algebra interpretation, not standard evaluations of a fixed ordinary code. PI203 proves

    PV₁ ⊬ L₂  iff  C_N is satisfiable for every ordinary finite N.

Use stable Boolean variable names and actual clause retention across stages, or the cumulative equivalent stage enumeration as in PI203; no clause is discarded on transition. For each fixed positive integer k, define a finite coefficient vector space V_(N,k) over F2 with squarefree monomial basis x^S for |S|≤k in the variables of C_N. Let f_c be the actual falsity-indicator polynomial of a literal clause c, i.e. the product of (1+x_i) for its positive literals and x_i for its negative literals. The empty clause gives f=1. Work in the Boolean quotient x_i²=x_i; every such polynomial has its unique multilinear squarefree representation. Form a matrix A_(N,k) whose columns are the actual coefficient vectors of

    x^S f_c    for c∈C_N and |S∪vars(c)|≤k.                           (1)

All columns fit V_(N,k); clauses with syntactic support>k legitimately contribute no columns at this degree, not permanent deletion from the full diagram. For fixed k this matrix is explicitly computable and has size polynomial in actual stage syntax/variable count (enumerate at most Σ_(j≤k) binom(n,j) multipliers per clause; expansion has at most 2^k terms).

Here is an exact *fixed-order cofinal rank target*:

    For every fixed ordinary integer k, under P≠NP there are
    arbitrarily large ordinary N such that
         rank([ A_(N,k) | 1 ]) = rank(A_(N,k))+1.                      (G*)

The extra vector 1 is the constant monomial. Equivalently there is a linear functional λ_(N,k) with λ(1)=1 and λ(x^S f_c)=0 for every column in (1). This is an ordinary finite coefficient-space nonzero/rank statement, not a requirement to return an actual selector or standard counterexample. No common k or uniform bound in N is asserted.

**Theorem.** G* is sufficient for the original bare PV₁ nonproof, and conversely bare nonproof implies its rank condition at every N,k (without needing P≠NP for the rank/nonproof equivalence).

Proof: If an actual earlier stage C_M with n_M variables is UNSAT, take k≥max(1,n_M). In its full Boolean polynomial space, 1 is in the ideal generated by its clause falsity indicators. Indeed the squarefree polynomial evaluation map onto all F2-valued functions on {0,1}^n is an isomorphism: subset incidence in cardinality order is triangular with diagonal one. With no satisfying assignments, the pointwise function ∏_(c∈C_M)(1+f_c) is zero, because at least one clause fails at every assignment. Thus

    1 = Σ_(nonempty J⊆C_M) ∏_(c∈J) f_c

in the Boolean quotient, and every summand is a clause indicator times another multilinear polynomial in those n_M variables. Expanding its multiplier proves 1 is a linear combination of columns (1) at degree k. All these same actual clauses and multipliers persist in every C_N with N≥M, and the identity remains valid after embedding the old variable space into the larger one. Thus G* fails for this fixed k at every N≥M, contradiction. Hence every C_M is SAT, and PI203 gives bare nonproof. Conversely a satisfying Boolean valuation of any C_N defines evaluation λ satisfying the rank separation at every k; PI203 completes the converse.

The use of **each fixed k and cofinally many N** is important. A proof of rank separation at one isolated constant k for every stage is insufficient. But one need not directly build a full-dimensional symbolic variety or a global atlas for arbitrary N at once: fixed-order certificates for arbitrarily high ordinary k, cofinally, already settle the endpoint. The matrix target is polynomial-sized in N at each such fixed order; nothing here proves it has the required rank under P≠NP.

## 3. Equivalent local parity models: a potential geometry construction, not claimed solved

The dual λ has a useful exact interpretation as a coherent family of local parity-weighted assignments on actual term/equality/activation variables. For every U of size≤k and each a∈{0,1}^U set

    μ_U(a)=λ(∏_(i∈U:a_i=1) x_i · ∏_(i∈U:a_i=0)(1+x_i)).

Over F2 these are weights in {0,1}, but sums are parity, NOT nonnegative ordinary probabilities. They satisfy:
* μ_empty=1;
* for U⊆V, |V|≤k, μ_U(a)=Σ_(b|_U=a) μ_V(b), by expanding x_i+(1+x_i)=1 for the extra variables;
* μ_U(a)=0 if a violates any actual clause wholly supported in U. Its indicator factor then contains the clause's falsity indicator as a factor, and the remaining multiplier expansion uses variables only in U, hence is annihilated by (1).

Conversely any such family of parity weights defines λ(x^S)=μ_S(all ones). For any polynomial supported within U, coherence and unique Boolean interpolation show λ(p)=Σ_a μ_U(a)p(a): it holds on monomials by the marginal condition and extends linearly. Thus each actual column (1) is annihilated and λ(1)=1. No genuine clause in the chosen scope may be omitted, including actual guard/definition/congruence/no-witness clauses. Separate local realizability of each chosen constructor/Horn fragment is NOT enough; coherence on overlaps and normalization are necessary.

This gives a concrete intended geometry route: use actual structural algebra to construct these fixed-order coherent local parity models for the **complete** ground stage, including all actual within-scope bad-type constraints, and establish G* under P≠NP. Constructor-word solvers, exact support-choice counts and interface tensor algebra are relevant only insofar as they help construct/verify these normalized compatible local extensions. Standard short-word or source-profile evaluations may be unavailable when a true FP refuter exists; symbolic one-generator interpretations are the correct objects. A fixed-order obstruction to coherence is a rigorous diagnostic, and a full stage that refutes G* at sufficiently high order would itself settle the endpoint in the opposite direction.

## 4. Recommendation

Redirect substantial effort to G* or another actual proof-specific nonzero criterion. Require every new geometry lemma to carry an explicit implication into such a complete actual-stage rank/extension condition, or identify a necessary missing assumption. The standard native-source geometry may serve as a subsidiary tool only when it is linked to a specific proof-certified normalization or to an actual symbolic bad-type constraint. Do not count additional affine examples, sparse gate designs, or ordinary standard-evaluation rank lower bounds as direct progress toward bare PV₁ independence merely because they increase a restricted resource.

This memo establishes the exact scope barrier and a mathematically sufficient, finite algebraic target. It proves neither G* from P≠NP nor the original independence result. No numerical toy control is needed for these metatheoretic implications, whose deductions use the already reviewed PI203/PI195/PI199 statements and the explicit finite Boolean-algebra calculation above.
