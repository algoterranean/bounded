# Z2571 — Uniform fixed-cap PV-provable proof transformer, and forced additive growth

Original Oliveira 5.15 still open (Oliveira arXiv:2504.04416, Eq.12). This result extracts a deterministic feasible **local predecessor EF proof transformer for every fixed old cap** under the hypothesized failed strict PIND in an EF-complete hull, and gives a quantitative obstruction to paying the whole internal proof chain. It strengthens Z2531 saturated-cap reservoir: no recursive saturation needed, and actual PV-provable local proof transformation rather than only existential cap. Does not give a cap-independent transformer or full chain. Sources: ordinary Buss witnessed ∀∃open / Σ1b conservation of S₂¹ over PV (e.g. Cook–Nguyen Logical Foundations of Proof Complexity, Buss textbooks and earlier ROOT2495); uses explicit earlier model arguments and literal compiler, not new witnessing theorem. Prior Cordón-Franco higher closure Z2555 remains separate.

## 1. Setup and persistent failure obstruction

Let H be a countable EF-complete PV model satisfying actual Tail(a) (original negated Ψ at a), with sound literal EF checker and actual LPV Cook transport as before. Co-final S₂¹ extensions exist by universal-open conservation and initial cut. Suppose fixed strict PIND instance fails in H; define monotone prefix pack B_i of the actual halving chain as Z2507/Z2523, i≤ℓ=|t|, with actual literal query F_i and EF proof predicate N(i,p) meaning p verifies EF proof of ¬F_i. Positive real packed witnesses exist at i=0, negative endpoint B_ℓ has an actual EF proof in H by completeness. By failed A half closure, no certified adjacent B positive/negative boundary anywhere in H. Z2531 persistence: any cofinal PV extension of H has no adjacent certified pair, even at new index (would be bounded by old tuple cap and reflected through EF-complete H). By ROOT2495 completion, in every cofinal S₂¹ extension of H, if N(j,p) for j>0, there already is a proof q with N(j−1,q); otherwise cofinal completion adds B_(j−1) witness while p remains, contradiction. Z2563 also preserves global Tail noPair in these repairs. No S₂ assumed in H.

## 2. Uniform fixed-cap theorem via compactness (no saturation)

**Theorem.** For every old code cap c∈H, there exists old code cap d∈H such that **every** S₂¹ model containing H via its full atomic diagram (possibly noncofinal) satisfies

    ∀ j,p [0<j≤ℓ ∧ p≤c ∧ N(j,p) ⇒ ∃q≤d N(j−1,q)].

Proof by contradiction. If no such d, for each d in H there is a model of S₂¹+atomic diagram(H) with indices j,p satisfying the antecedent and with no predecessor proof ≤d. Introduce constants j,p and all conditions ∀q≤d ¬N(j−1,q), for each old d. Any finite subset satisfiable by choosing largest named old d. Countable compactness gives common S₂¹ model A containing H and j,p satisfying all exclusions. Take initial segment generated cofinally by H inside A. It is closed under all fixed PV functions because H is closed and polynomial length majorants exist in H; bounded induction S₂ persists by standard initial cut lemma. Both j,p retained by old bounds ℓ,c. All actual open proof checks and bounded exclusions absolute to the cut. Thus this is a cofinal S₂ extension of H with successor proof but NO predecessor EF proof (every q in cut below some old d), contradicting Z2531. This proves the uniform cap d across **all** ambient models, not merely one countably saturated ambient. This is genuinely stronger than previously obtained total reservoir.

## 3. Feasible witnessed transformer proved by PV

By first-order compactness/finiteness of proof, the theorem for fixed c,d is provable in S₂¹ using only a finite conjunction δ of actual open atomic diagram facts of H. Replace all finitely many named H constants used (including formula parameters, ℓ,c,d, extra diagram values) by free parameters u, universally close the theorem with open guard δ(u). Rewrite as

    ∀u,j,p ∃q≤d(u) [
      (δ(u) ∧ 0<j≤ℓ(u) ∧ p≤c(u) ∧ N(u,j,p))
      ⇒ N(u,j−1,q)].

If antecedent false use dummy q=0 (nonnegative cap), so this is strict Σ1b witnessing form with actual PV open checks. Buss S₂¹ witnessing yields one actual FP function f_c(u,j,p) (fixed exterior algorithm for this cap and finite diagram) computing such q, with correctness provable in S₂¹(PV). After substituting f_c the resulting implication and output cap bound are universal-open; by ordinary S₂¹/PV conservation they are provable in PV₁. Thus we have an actual **guarded PV-provable deterministic predecessor proof transformation**, not merely semantic existence, for every fixed old cap. No assumption EF has feasible interpolation. The construction is nonuniform in c/H: compactness does not supply an effective global selector for finite diagram proofs. The finite parameters are actual values in H; δ holds there and in every extension. This includes PV H itself, not just S₂ ambients.

In fact this gives an exact local equivalence for the monotone prefix family in EF-complete H with positive base and negative endpoint:
- no actual adjacent positive/negative certified boundary in H (equivalently no adjacent B(t) true/B(t+1) false, by EF completeness),
- for every old cap c, such uniform ambient bounded predecessor transformer exists (given actual completion assumptions).

Reverse: if H had a certified adjacent boundary i, i+1 with negative p, choose old cap c≥p; the transformation returns predecessor proof in H and contradicts the actual positive witness by soundness. Forward: uses absence of any adjacent certified pair in cofinal extensions by bounded reflection, then §2 and §3. The equivalence is a reformulation of this concrete family, not proof that any transformer yields an unbounded proof chain. It is a feasible proof-reuse target for the literal EF/ER compiler, now derived from model failure rather than an extra conjecture on source annotations.

## 4. Quantitative obstruction: each sufficiently large cap transformer must make a big jump

Choose paid old proof length L (represented unary marker) with code cap c=2^L−1. Let p_ℓ be actual old negative endpoint proof, length L0≤L. Work in a cofinal S₂ ambient N (exists), which still forbids any certified boundary and satisfies all finite diagram guards. Let f_L be any fixed FP predecessor proof transformer correct on every j>0≤ℓ and input proof length≤L (in this ambient), possibly extracted by §3. Suppose for a paid integer B the following two properties hold:

    L0+ℓ·B ≤ L,
    for ALL such j,p, |f_L(j,p)| ≤ |p|+B.

Then obtain contradiction: in N perform the internal backward chain starting at j=ℓ, proof p_ℓ, repeatedly applying this ONE fixed f_L to get proof of predecessor. At each step r, length ≤L0+rB≤L holds by local arithmetic and finite-prefix PIND. Precisely, strict Σ1b assertion “there exists actual packed proof path of first min(|x|,ℓ) steps with proof check at corresponding row, adjacent f_L equality, and length≤L0+rB at each position r” is verified by fixed PV scan; paid pack length polynomial in ℓ,L plus explicit old parameter lengths, unary target length ℓ exists. Base singleton, append one actual f_L output preserving checks, apply S₂ PIND **in N only**. End yields actual proof of ¬F_0, contradicts old B_0 witness by soundness. Alternatively use an actual cut-off iteration retaining same paid length bound; no unbounded EF proof induction used.

Therefore, for B=floor((L−L0)/ℓ) (ℓ>0), every such fixed-cap correct transformer in N has some valid represented input (j,p) length≤L for which output length is **strictly greater** than |p|+B. This jump bound holds even for cap-specific nonuniform transformers from §3. Quantifies the earlier cap escape: merely polynomial running time/output per local transformation does not suffice. A cap-independent amortized additive/whole-path bound, if actually proved for the literal predecessor source, would rule out this PIND failure. We have not proved such a bound or supplied an actual literal EF shortening algorithm with that property. If one raises L after a jump, compactness returns a different finite-diagram proof/function, not an internal uniform algorithm.

Prior Z2531 fixed-cap frontier already yields existence of predecessor proof beyond every cap. The new claim is stronger in *proof transformation* scope (all ambient models, fixed deterministic PV-certified map) and the explicit additive jump characterization; it does not by itself yield standard EF proof-size lower bound, because H, L and diagram parameters are nonstandard.

## 5. Limit of removing the cap

One might carry out the type argument with p unbounded rather than p≤c and exclude q≤t(p,u) for every PV term. Compactness would then justify recut cofinally generated by H **and p**. This need not be cofinal over H. Actual EF proof p might lie beyond all old H code bounds, hence forbidden-adjacent-pair reflection no longer applies. Even if local proof length≤Q of its old formula, numeric proof code can escape old cofinal cut. Z2563 global noPair/tail preservation also only within cofinal extensions. Thus no justified cap-independent open conservation from this method. The exact failure is retaining input proof in the H-cofinal recut; j alone remains small old-bounded. Uniform cap-dependent transformer sequence does not settle named-anchor PIND-rule consistency Z2555.

## Verification

Lean4.26.0 Std, CapTransform2571.lean: four clean principal axiom audits (1 free), no sorryAx. Logical kernel of compactness cap interface, impossibility at an actual frontier, standard finite additive path bound, and terminal conflict. Standard finite induction in kernels is NOT invoked as model-level induction in H; model proof uses literal strict bounded-prefix PIND only in ambient S₂. Compactness, witnessing/proof extraction and nonstandard model interpretation use established external arguments; no numerical simulation or compiled actual f_c (depends on hypothetical model/finite diagram). No push.
