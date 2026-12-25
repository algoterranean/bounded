# P841 — Independent source audit of the pinned Oliveira 4.4 candidate

**Verdict:** Strong source-level correspondence PASS, with an important reproducibility qualification. The pinned repository contains an actual first-order Log-formulation of the monotone clique lower bound and a claimed finite derivation in an explicitly transcribed fragment of Jeřábek's PV₁. It is not merely a proof of a classical finite clique theorem. The exact target axioms, quantifiers, arithmetic sort interpretation, direct unbounded-gate model and size accounting checked below align with the published question as a natural precise formalization. I found no defect in those checks. I did **not** independently run the complete Lean kernel build in the present environment, nor independently inspect every one of the constructive lower-bound combinatorial modules or establish literature priority. Therefore this is a substantive independent source/statement audit, not a newly verified kernel result or announcement that the conjecture has been settled beyond review.

## 1. Exact artifact accessed, no substitution of restored older code

The GitHub connector resolved the exact [commit 9dcae6190db06a0a02c00733ce833d3fbb44f746](https://github.com/algoterranean/oliveira/commit/9dcae6190db06a0a02c00733ce833d3fbb44f746) of algoterranean/oliveira. I fetched the relevant source files at that ref, then independently made a read-only shallow clone in temporary storage. Direct git clone and git rev-parse confirmed HEAD is exactly that SHA. Git status on the clone was clean. This is the standalone renamed src/FeasibleLowerBounds repository, not the restored research/formal/paper4 variant. Three remote blob IDs independently agreed with git hash-object of the clone:

- JerabekTheory.lean: e7611222effbcf1fdd978da2a1ffe06020442bb8.
- WideClaim.lean: 1cd7303dc4b90127af5ada9ec6cfce1be23d91e9.
- Oliveira.lean: 2f12868ce5b9bbe750d16be09c50915ddf67766c.

Pinned [lean-toolchain](https://github.com/algoterranean/oliveira/blob/9dcae6190db06a0a02c00733ce833d3fbb44f746/lean-toolchain): Lean 4.37.0. Lake pins cslib-frontier 1e4bcb30415dea45b425c312ac264677369a52ea, via manifest cslib 563b555c8d96cd552e9943adf7bf560801c12603 and mathlib b19a33db3379b26e9dd8e640ee93c4f0548fca0a. This is a different toolchain from the original PNP project's 4.26.0.

## 2. Primary mathematical sources, not just documentation

- I inspected Oliveira, [*Meta-Mathematics of Computational Complexity Theory*, arXiv:2504.04416](https://arxiv.org/pdf/2504.04416), Open Problem 4.4 on p.14, §§2.2.1,4.1. The question is, for each fixed ℓ≥1, existence of constant k such that PV₁ proves a size lower bound n^ℓ for every monotone circuit computing k-clique on n-vertex graphs. Section 4.1 defines the stronger Log-formulation convention: n is the length of a supplied word N, descriptions/witnesses are polynomial in n, and a correct finite counterexample is existentially produced for each too-small candidate. It does not prescribe one unique byte-level monotone circuit encoding for Problem 4.4. Section 2.2.1 explicitly identifies Jeřábek's formulation as an appropriate presentation equivalence.
- I inspected Jeřábek, [*The strength of sharply bounded induction* (2006), primary preprint pp.2–3](https://users.math.cas.cz/~jerabek/papers/t02.pdf), Definitions 2.1 and 2.2, including the visual PDF image at p.2 to disambiguate the OCR of the smash recursion. The source defines T₂⁰ in L={0,S,+,·,≤,#,length,MSP}, adds the name and guarded limited-recursion function formation schemes and open PIND to get PV₁. This is a genuine published PV₁ variant, not an alternative stronger theory invented in the candidate repository.

## 3. Jeřábek transcription: exact comparison

I inspected the pinned [JerabekLanguage](https://github.com/algoterranean/oliveira/blob/9dcae6190db06a0a02c00733ce833d3fbb44f746/src/FeasibleLowerBounds/JerabekLanguage.lean), [JerabekTheory](https://github.com/algoterranean/oliveira/blob/9dcae6190db06a0a02c00733ce833d3fbb44f746/src/FeasibleLowerBounds/JerabekTheory.lean), JerabekFormula, JerabekInduction, JerabekCompiler, JerabekReduct and the standard/first-order proof bridge.

### Signature and arithmetic axioms

The Lean `Basic` inductive family is exactly the seven function symbols zero, successor, plus, times, shift, length and smash; the sole relation is binary le. Equality is the first-order logical equality. `Symbol.name` names an actual finite term in a finite variable context, and `Symbol.recursion` takes four actual symbols with arities n, n+2, n+2, n+1, producing arity n+1. The mutual inductive term/symbol construction is inductive syntax; it does not postulate arbitrary semantic functions or cyclic definitions.

All twelve basic axioms in Definition 2.1 match the constructors:

- az, add: addition at zero and successor.
- mz, mul: multiplication at zero and successor, in the published argument order.
- oz, order: 0≤x and Sy≤x iff y<x, where strict order is le and inequality.
- first, bit: shift by 0 is identity and a shift is either twice the next shift or that plus 1.
- empty, more: zero length and nonzero length equals successor of the length of half.
- unit, smash: 0#1=1 and the nonzero-guarded conjunction x#1=2(half(x)#1), y#x=(y#1)(y#half(x)). I verified the source page visually; this avoids an OCR misreading of half as length.

All are universally closed by actual first-order syntax. The constructors do not silently assume a semiring or natural-number carrier.

### Induction and recursion

`Pred.Sharp` requires basic arithmetic terms in atoms and in bounded quantifier bounds, and `Pred.ball` renders precisely a universal over x≤length(t) for a term t in the outer context. Negation/implication encode the other classical connectives and bounded existential; therefore it is the published sharply bounded basic-language grammar. `Pred.QF` permits extended function terms with no quantifiers. The actual formula-instantiation theorem `induction_iff` has ordinary step x→Sx for IND and half(x)→x for PIND with universally closed free parameters. No induction over arbitrary propositions is packaged as an axiom.

The four recursion clauses are exactly Jeřábek's: an unconditional bound; initial value only if within the bound; even-step equality only for a nonzero predecessor and a step value within b(x,2y); odd-step equality only if its step value is within b(x,2y+1). In particular the compiler does not claim equations on failed guards. The source term recursion puts the index/result first, whereas the named target recursion puts parameter vector first. `stepArgs`, `front`, `back`, and the corresponding evaluation theorems implement this exact permutation. The reduct's start/even/odd use the guarded axioms, not an assumed totality/equality outside the guards.

`PV₁ : L.Theory` is the set of these axiom sentences with Sharp IND and QF PIND. `Fragment` uses the same arithmetic and definition axioms, ordinary IND only when both Sharp and QF (open basic), and PIND only for atomic equality/order predicates. `fragment_subset` proves literal axiom inclusion by constructor cases. Thus lower bounds proved from Fragment do not use a stronger induction scheme than Jeřábek's PV₁. The checked direction needed is weakening into PV₁, not proving the two systems equivalent.

### All-model interpretation and actual first-order derivability

`JerabekReduct.reduct` constructs the source Presentation for an arbitrary model of Fragment, with the same carrier, actual arithmetical operations and compiled named terms. The resulting `Presentation.internal` is the two-sorted interpretation constructed by WordInterp/WordModel: its string carrier is the original word carrier; its number sort uses canonical length markers (all-ones word of represented length), with length/plus/times/bit and bounded iteration verified from the word laws. This is a genuine Log interpretation; it does not quantify unrestricted numeric values as if every could be materialized as a length. The word-law proof constructs the VPVModel fields, rather than assuming a VPV structure in the target fragment. In particular `Erase.strings` proves every tuple of first-order carriers has a corresponding all-string context, and the length-marker supply theorem goes the other way for each internal number.

The custom first-order proof object has theory leaves, congruence/equality, universal instantiation, Henkin counterexample terms, propositional tautologies, and modus ponens. A counterexample term is interpreted by a genuine choice of a counterexample when one exists; the soundness proof makes its witness rule valid in each nonempty model. The completeness proof obtains a quotient model from a consistent valuation, so `FirstOrderProof.complete` maps semantic entailment to `Proves`. The inductive support theorem isolates finite axiom leaves. `OliveiraSentence.Bound φ` has a proof from PV₁ and separately a finite set of Fragment axioms proving the **same** φ. Even independently of this custom calculus's detailed relation to a conventional handwritten proof system, the model entailment is in the exact first-order signature, so the usual first-order completeness theorem suffices for existence of a textbook derivation. No proof-size bound or serialized proof among these axioms is supplied.

This is more than an argument that the target follows in some standard interpretation or an abstract stronger model; the relevant direction is every arbitrary model of the exact axiom fragment → source semantics → indicated first-order consequence. The standard numerical interpretation in JerabekNat/JerabekStandard separately checks absence of vacuity. The proof source is long; I did not reproduce every intermediate arithmetic/word-law lemma by hand, and the missing independent kernel execution below prevents claiming I freshly certified the full dependency closure.

## 4. Exact Wide.sentence versus Open Problem 4.4

At the pinned [Oliveira.lean](https://github.com/algoterranean/oliveira/blob/9dcae6190db06a0a02c00733ce833d3fbb44f746/src/FeasibleLowerBounds/Oliveira.lean), theorem44 (for fixed external ℓ) sets k=ℓ+max(2,ℓ)+2 and gives a common standard N with:

1. Bound (Wide.sentence ℓ k N), i.e. finite derivability of the exact sentence described below.
2. In every model of Fragment the corresponding numerical gate lower bound on correctly computing wide circuits.
3. The same strict n^ℓ<s gate inequality on every ordinary finite DAG computing clique, at the same threshold.

For ℓ=3 this gives k=8 for arbitrary finite fan-in; the separate binary theorem gives k=4. No optimal k is needed for Oliveira 4.4. The external parameter ℓ is separately fixed, not an internally quantified arbitrary exponent.

**First-order quantifier pattern.** [OliveiraSentence](https://github.com/algoterranean/oliveira/blob/9dcae6190db06a0a02c00733ce833d3fbb44f746/src/FeasibleLowerBounds/OliveiraSentence.lean) defines lower(p,q) as universal closure of a first-order implication from compiled open premise to actual existential quantification of a single counterexample word satisfying the compiled check. Wide Params consists of seven string variables: width-marker, charged gate-count-marker, last-slot-marker, gate flags, references, source enable mask, source entries. Their represented lengths are respectively n,g,b for the first three. The checked formula is literally

    ∀ seven words [
       n≥N ∧ g≤n^ℓ ∧ b≤n²+g+2 ∧ valid(circuit,n)
       → ∃ G (SimpleGraph(n,G) ∧
              circuit_accepts(G) ≠ clique_k(G)) ].

The premise/check are compiled from actual fixed open two-sorted formulas into the one-sorted language; `lower_iff`, `Wide.premise_iff`, `Wide.check_iff`, `Wide.no_circuit`, `wide_iff` and `size44_iff` prove the readback on arbitrary models. The check is an independent actual circuit and graph evaluation, not a purported trace, refuter-success flag, or existential assumed selector. Although the outer existential graph variable is not written with a literal bound in the AST, Graph.simple includes len(G)≤n², so the witness is polynomially bounded in the Log parameter. The description variables may have ignored tails, which does not weaken the claim for canonical polynomial-length codes.

**Graph and target.** Graph.simple uses the actual symmetric n×n row-major bits, zero diagonal and length at most n²; Graph.has asks for an actual represented set of exactly k vertices forming a clique. Graph.test_spec identifies its fixed-k bounded search computation with that property in arbitrary models. Ordinary.encode and clique show readback to every finite simple graph and ordinary k-element vertex set. Orientation duplicates do not change the value on simple graphs.

**Exact wide circuit semantics.** In WideLayout a circuit has rows 0,...,g (last is an output row) and slots 0,...,b. Each slot reads the first indicated earlier gate reference or falls back to a local graph-edge or constant. Source.legal restricts an enabled local vertex set to size 0 or 2, and a disabled source is false; hence no arbitrary higher clique tests or external advice enter as input primitives. On the valid simple graph promise a size-2 source is exactly an edge, and size zero behaves as true. Gates are direct forall/exists of their operand values according to an AND/OR flag. References only evaluate earlier rows. WideSemantics.evaluated, unique and correct show a represented direct trace exists, is unique at all valid rows, and agrees with binary expansion, with model-internal (possibly nonstandard) row and slot counts. WideFold's scan induction tests only bounded row/bit agreement; it is not a classical exhaustive evaluation of all nonstandard assignments. Thus the variable gate semantics is not merely an externally correct circuit evaluator.

**Polynomial expansion and gate count.** The binary fold has exactly (g+1)(b+1) charged binary gates; the extra output row is uncharged in g, so the proved lower bound is actually slightly stronger than counting that row. From g≤n^ℓ, b≤n²+g+2 and n≥10, WideSize.size_bound proves in the internal model that expansion size is ≤n^{ℓ+max(2,ℓ)+1}. The binary lower bound at that exponent uses fixed k=ℓ+max(2,ℓ)+2. This is the explicit internal cost, not an appeal to informal polynomial overhead. Strict >n^ℓ is stronger than Oliveira's at-least n^ℓ wording.

**Coverage of arbitrary fan-in.** The ordinary DAG uses a finite set of distinct operands at every gate; repeated wires are redundant for AND/OR, shared gates remain shared, both empty and unit gates are handled, and a direct output pin is represented as singleton OR in the free output row. OliveiraSlots injectively addresses the two constants, n² possible ordered graph pins (actual edge pins exclude self loops), and s prior gate addresses in n²+s+2 slots. The remaining padded slots use neutral constants. OliveiraPacking proves this representation preserves all direct gate values and meets the wide slot bound for every ordinary DAG. Wide.supply/read_supply represents every internal Wide.Circuit, including nonstandard heights and slots; the internal theorem is not restricted to those produced by the standard-only packer.

**Precise qualification.** Oliveira 4.4 leaves the exact circuit code unspecified. This is a natural standard set-of-distinct-operands encoding consistent with the Log convention and direct arbitrary AND/OR semantics; the slot bound is not a restriction on ordinary monotone circuit fan-in after removing duplicates. The repository does not prove a byte-level conversion theorem for every other independently chosen first-order circuit encoding or for arbitrarily long nonstandard multiset-wire descriptions. Its ordinary packing covers all finite circuits and its internal theorem covers all ordered rectangular descriptions with the stated polynomial slot capacity. If a reviewer demands a specific published alternative encoding, exhibit and prove internally the conversion/normalization for that encoding. Standard representability alone cannot certify an arbitrary nonstandard-model equivalence. Since the published text does not choose such an alternative, this is a correspondence qualification rather than a discovered counterexample to the candidate's Log theorem.

## 5. Independent build attempts and reproducibility evidence

Direct GitHub connector and git clone both succeeded and agree on the exact pinned revision. The clean clone contains 317 Lean source files. A static scan for declaration-level axiom/sorry/admit/unsafe and sorryAx/unsafeCast found no such declarations in src; the only noted sorryAx occurrence in Audit.lean is its explanatory comment. This static scan is not a proof dependency check: imported dependencies may have declarations, and source elaboration/kernel execution is the actual arbiter.

Audit.lean contains printed axiom checks for the summary theorems and an executable run_cmd that rejects any collected axiom beyond propext, Classical.choice, Quot.sound for theorem43, theorem44, theorem44_binary. The README states 913 declarations audited; the exact code of that guard was inspected, but I did not independently execute it. The connector found no push workflow runs on this pinned commit. No claim of verified remote CI is made.

I checked PATH and bounded filesystem locations for lean, lake and elan; none was installed. A HEAD request to the exact Lean 4.37.0 release confirmed the Linux archive is accessible and approximately 630 MiB (661,249,391 bytes), before installing Mathlib and pinned CSLib caches/build artifacts. The parent specifically requested not spending the entire cycle on installation; a fresh full Lean reproduction was therefore not performed. Reproducible commands from this exact clean clone are:

    lake build FeasibleLowerBounds.JerabekTheory
    lake build FeasibleLowerBounds
    lake env lean Audit.lean
    lake env lean OliveiraSmoke.lean
    lake env lean ParitySmoke.lean
    lake env lean Smoke.lean

A later fresh environment with the pinned toolchain/cache should run all of them and record exact command outputs and collected axiom dependencies. Do not report the static inspection as having executed these commands. The restored in-project paper4 tree was not substituted to claim success at the standalone revision.

## 6. Recommendation

The candidate's most significant feature is that it explicitly formalizes the published first-order axiom system and connects an actual **existential mismatch sentence** to the numerical lower bound in every model, including unbounded finite fan-in at the charged gate scale. This addresses the precise kind of correspondence gap that would invalidate a mere classical circuit theorem or a proof under a hand-assumed stronger internal model. I see no obvious hidden stronger induction, no hypothetical circuit-generating algorithm premise, no extra selector input, no erroneous binary-only interpretation, and no LogLog inflation in the inspected interfaces.

Recommended statement to the research group: *The pinned artifact is a credible proposed resolution of Oliveira 4.4 for its precise natural Log encoding, with a source-level independent audit of Jeřábek axioms, finite-derivability interface, and direct arbitrary-fan-in statement. An independent fresh kernel build and full combinatorial/peer review remain necessary before an unqualified public claim.* The broad prior-work and priority assessment are separate tasks. No conclusion about unrestricted circuits, P versus NP, or independence follows from this monotone lower-bound proof.
