# PI-213 · A lopsided local compatibility certificate for actual finite ground choices

Cycle 562. Dependencies [L548](../results/L/cycle548.md), [L540](../results/L/cycle540.md), [L532](../results/L/cycle532.md), [PI-203](padded_type482.md), [L476](../results/L/cycle476.md). The original actual PV language, marked native v1, true origins, W/D and original inclusive clock are unchanged. This gives a constructive/sufficient **positive** finite-stage satisfiability criterion from certified actual forbidden choice supports, beyond solving bounded pairwise choice constraints. It does not establish that the actual ground sequence obeys the criterion.

## 1. Actual complete forbidden supports, not presumed independent theorem clauses

Fix one actual finite padded-clock or direct-term ground stage. Use L540's exact projected-satisfiability activation encoding of all genuine formula roots, actual equality/operation/relation congruences and charged authentic auxiliary tables. The finite selector choice rows indexed by i each have nonempty finite domain A_i of allowed choices. Once all rows are fixed, the stated Horn residual is checked by the actual least closure construction. L548 gives a way of certifying a finite list C of forbidden partial choice assignments via per-rule compatible support-union proofs and conflict roots. For the current theorem require that list to be both sound and **complete for conflicts on full row assignments** in this specific actual activation representation:
    full choice assignment a reconstructs a satisfying ground stage
       iff no partial assignment σ in C is contained in a.
This follows from L548's checked closure/support conditions if available, not from an assumed pairwise cap, nor from retaining only some inconvenient actual ground equations. Duplicate partial supports harmless. Each support chooses one concrete allowed value in each of a subset I_σ of rows; internally inconsistent supports are impossible and may be discarded by direct check. Empty forbidden support means actual unavoidable conflict, so positive criterion below then fails.

The rows are auxiliary finite choices, not independent truth values of actual PV formula atoms: a completed row assignment is accepted only through the certified Horn/full-stage reconstruction. A compatible multidimensional row assignment may have many equivalent choices yielding the same ground E,A model, so counts below count **compatible row selections**, not distinct unlabeled partial algebras.

Choose a positive rational probability p_i(a)>0 on each A_i with Σ_a p_i(a)=1, and take the product distribution on all complete row choices. Nonuniform probabilities allowed; no external stochastic semantics of PV is introduced. Define bad event B_σ={a extends σ}. Its exact probability is
    p_σ=∏_(i∈I_σ) p_i(σ_i).
This probability space is only a finite combinatorial certificate aid for the ACTUAL forbidden support list.

## 2. Lopsided conflict graph is the correct weaker dependency graph

Define graph Γ on the forbidden supports, joining σ≠τ if they give **different** concrete choices on any shared row. Supports that overlap only on equal choices are nonadjacent; disjoint supports also nonadjacent. This is generally sparser than the ordinary variable-overlap graph.

**Conditional avoidance lemma.** If T is any set of nonneighbors of σ and conditioning avoidance has positive probability, then
    Pr(B_σ | ∩_(τ∈T) ¬B_τ) ≤ p_σ.

Proof: sample the full product choice vector A. Construct A' by resetting all rows i∈I_σ to the fixed σ_i and leaving all other choices unchanged. Its distribution is the actual product distribution conditioned on B_σ (independence of rows; positivity of p_σ). If any compatible event B_τ with τ∈T held in A, it still holds in A', because resetting shared rows assigns precisely the same choices τ requires, and its other rows were untouched. Therefore avoidance of every τ in A' implies avoidance in A pointwise. It follows that Pr(avoid T | B_σ)≤Pr(avoid T). Bayes gives the claimed conditional upper bound. This handles even repeated identical supports, overlapping multirow choices and arbitrary positive nonuniform row probabilities. It is not valid to omit graph edges when two supports give inconsistent values on some shared row; mutual exclusivity can make avoidance of one INCREASE the other's probability.

## 3. Exact sufficient rational positivity certificate

Suppose one supplies numbers x_σ rational with 0≤x_σ<1 and verifies, for each actual forbidden support,
    p_σ ≤ x_σ ∏_(τ∈Γ(σ))(1−x_τ).
Then the probability of a compatible complete assignment is at least
    Pr(∩_σ ¬B_σ) ≥ ∏_σ(1−x_σ) > 0.
This is the asymmetric lopsided local lemma in the above finite setting; we include the proof to specify exactly which dependency premise is used.

Induct on the size of a conditioning set S of other bad events, proving first that all such simultaneous avoidance events have positive probability and second that
    Pr(B_σ | avoid S) ≤ x_σ.
Empty S follows from p_σ≤x_σ. Positivity for a set of size s follows by ordering its events and multiplying the conditional avoidance factors using bounds on strictly smaller conditioning sets; each factor≥1−x>0. For the conditional bound at size s split S=N∪T into neighbors N of σ and nonneighbors T. If N empty use the conditional avoidance lemma, ≤p_σ≤x_σ. Otherwise
    Pr(B_σ | avoid S)
       ≤ Pr(B_σ | avoid T) / Pr(avoid N | avoid T)
       ≤ p_σ / ∏_(τ∈N)(1−x_τ)
       ≤ x_σ.
For the denominator order N and apply induction to each τ conditioned on T and earlier N members (strictly fewer than s). The last inequality uses the assumed product over all neighbors and that omitting factors 1−x≤1 can only enlarge the denominator relative to the full product. Inductively all claims hold. Chain-rule product over all bad events yields the displayed positive bound.

**Consequence for actual ground stages.** Given a complete certified support family and its positive rational local-lemma certificate, the actual finite ground stage SAT follows: some complete row choice avoids every actual conflict support; its true activation/Horn closure yields a satisfying interpretation by the premise in §1. This gives a concrete quantitative target different from merely saying solve an arbitrary CNF. If one can supply such certificates at every genuine padded/direct ground stage, PI203 implies the desired bare original nonproof. We have not exhibited such certificates for all actual stages. No claim any distribution or witness values found for a synthetic support corpus solve an actual PV stage.

Verification of a supplied rational certificate is polynomial in the explicit charged support lists, conflict graph and rational bit lengths: exact products and inequalities, denominator lengths summed over factors, no probabilistic sampling needed for verification. The positive existence result supplies row choices by finite search (not necessarily polynomial-time); one may then reconstruct and check actual Horn closure. If every row has uniform d_i choices, the number of compatible complete row selections is at least
    (∏_i d_i) · ∏_σ(1−x_σ).
The integer count is at least the ceiling of that rational. This is not a direct count of distinct term quotient models because projected activation can have multiple witnesses. It is possible for the local lemma condition to fail even when solutions exist; failure is not an UNSAT certificate.

Example of potential benefit within a synthetic finite choice family (not an actual whole stage): binary rows x_0,...,x_7 and forbidden supports {x_0=1,x_j=1} for j=1,...,7. Each event p=1/4, naive union bound 7/4 fails, variable-overlap graph is a clique; conflict graph above has no edges and x=1/4 verifies positivity. Row x_0=0 indeed avoids every support. Distinct actual support families with many shared consistent branch guards may similarly have fewer lopsided edges than variable overlap would suggest; proving completeness and actual bounds for the real PV instances remains necessary.

## 4. Deterministic construction under a stronger elementary certificate

There is also a simple genuinely constructive polynomial-choice alternative when
    Σ_σ p_σ < 1.
Maintain the exact conditional expectation of the number of violated supports after fixing some rows. Each term is zero if any chosen row contradicts the support, otherwise product of still-unfixed required-value probabilities (or 1 when fully matched). At the next row, the old value is the p_i-weighted average of the values after its individual allowed choices; choose a value with no increase. All terms are explicitly known rationals, so check each value and update deterministically in polynomial time in actual explicit rows/supports and rational encodings. After all rows fixed the potential is a nonnegative integer <1, hence zero. Reconstruct the actual Horn closure. This proves actual stage satisfiability via a concrete finite choice certificate when the stronger inequality holds, with no randomized success probability or arbitrary global SAT oracle. It is not a constructive algorithm under the weaker lopsided certificate alone.

This distinction matters: exact forbidden support list plus useful positive inequalities yields a positive actual stage certificate; uniformly finding all needed supports, probability certificates or deterministic compatible choices across the actual stage family is wholly open. E477's noncomputable coherent path obstruction under standard truth is not contradicted by finding one correct finite-stage assignment at a time. There is no assumption of a single coherent computable infinite sequence, no standard raw machine realizing the entire bad type, and no implication from the number of support rows alone to original independence.

[Finite controls](../experiments/choice562.py) check exact conditional avoidance inequality for compatible supports with nonuniform finite products, exhaustive small local-lemma certificate instances and probability bounds, and deterministic conditional-expectation assignment on union-bound cases. Synthetic support families only; actual L548 provenance completeness must be separately verified.
