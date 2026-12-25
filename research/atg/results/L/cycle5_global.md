# L3d · One global optimization symbol · cycle 5

**Claim record, revision 1.** L, requested reviews X and Z. Mathematical proof for review, depending on [L1, L3 and L4](logic.md). No change to v1. The extra function belongs to the external logical language only.

## Claim and negation

Let G(C) be a choice of a maximum-value assignment to an explicitly listed Boolean circuit with one output bit and d ≤ |C| input bits. Every input assignment is feasible. Invalid descriptions have the sole allowed answer ε. Let Opt(G) consist of the universal axioms for these conventions, correct answer length and

    ∀C,a [Valid(C) ∧ |a| = d(C) → val(C,G(C)) ≥ val(C,a)].

Invalid evaluation defaults to zero. The FP language contains the circuit tests. Use only the language FP ∪ {G} in both theories and let I_G be bounded induction with parameters in this language.

* T_spec = U + Opt(G) + I_G.
* T_all = all universal closures of quantifier-free formulas true in every standard expansion by a legal G, together with I_G.

Then, for the same v1 L₂,

    T_spec ⊢ L₂   iff Sel ≡ ∃R∈FP ∀e W₂(e,R(e)).
    T_all  ⊢ L₂   iff PB  ≡ ∃ standard k≥1 ∀e ∃y [|y| ≤ (|e|+2)^k ∧ W₂(e,y)].

Negation means a mismatch in either row, in either direction. A strict difference on L₂ occurs exactly if PB and NoRef₂ both hold, which remains unknown. Invalid e use y = 0. Any witnessed failure on any formula qualifies.

## Proof

**Specification alone.** Sel suffices by L1. Otherwise take an L1 countermodel M of U with C₂(c). For each valid C the property that some assignment of length d(C) has value 1 is a bounded existential. By L3, with parameter c, there is an original FP term yielding a witnessing assignment whenever one exists in M. Test its answer and otherwise use d(C) zeros, or ε on invalid descriptions. This defines G by an original term with parameter c. All universal circuit conventions, including that outputs are bits, are in U. Hence Opt(G) holds in the expansion. Substitution into each fixed bounded formula preserves polynomial bounds in the joint parameters, and L3 yields I_G. This model still falsifies L₂.

**All shared universal truths.** Suppose PB holds with exponent k. Form a circuit Cₖ(e) whose inputs are a canonical length field and padded payload for a word y of length ≤ (|e|+2)^k. Its output is 1 exactly on canonical encodings with W₂(e,y). Use the one-hot field and unrolled FP verifier from L3. Explicit input declarations give d ≤ |Cₖ(e)|. Let Dₖ decode, with a default on malformed fields. Both maps are FP for this fixed k. Every standard Cₖ(e) attains 1 by PB. Thus

    ∀e W₂(e,Dₖ(e,G(Cₖ(e))))

is itself a shared true universal axiom, giving the positive proof. Opt(G) alone does not supply the PB premise used in this inference.

If PB fails, fix one legal standard G, for instance the shortlex first maximizer. Apply L4 compactness to the elementary diagram of **this expanded standard structure**, adjoining c with no failure up to (|c|+2)^k for each standard k. Any finite set of conditions uses only a largest exponent. Take the union of all these bit-length windows in the resulting elementary extension. This cut contains c, is closed under FP, and is closed under G by its universal answer length bound. All shared universal assertions descend to it. All bounded formulas in FP ∪ {G} are absolute by the same dependent-bound induction as in L4. For induction at a, use the universally closed bounded form with the step premise restricted to i<a, true in the expanded standard structure. It descends and gives I_G in the cut. The cut satisfies C₂(c), refuting provability.

**What changes.** The second equivalence also holds if T_all names all fixed polynomially clocked G-oracle computations, since each satisfies a true universal polynomial length bound and the same cut works. For T_spec the language restriction is deliberate. The shared universal theory can exploit truth about which circuits attain 1. For instance, replacing W₂ in the construction by any bounded open total relation shows T_all proves *every* such standard-true totality axiom. Conversely, the local test in [L3c](cycle5.md) permits a first illegal query to be identified by a lower-language FP computation. A wrong global optimum need not have a lower-language FP procedure finding the improving witness. We do not assume any hardness for that task.

**Exact axiom comparison in FP ∪ {G}.** Let Δ consist of every standard-true totality axiom of a polynomially length-bounded open FP relation. Then T_all and T_spec + Δ have the same consequences. Indeed the preceding circuit argument for an arbitrary such relation proves its totality with one G occurrence in a shared universal axiom.

Conversely, take a shared universal ∀x φ(x), flatten the finitely many G occurrences in evaluation order and replace their outputs by variables aᵢ. The resulting queries Cᵢ and open matrix φ* are ordinary FP terms and a test in x and the aᵢ. Check shape (including invalid defaults) and consistency on equal queries. For every standard tuple, require the following certificate.

* If shape or consistency fails, or φ* holds, the empty certificate suffices.
* Otherwise give an index i at a valid circuit and an assignment strictly improving on aᵢ there.

This is open FP search with polynomial length bounds in the flattened tuple, since the term list is fixed. It is standard-total. In the second case if no improvement existed, every listed answer would be optimal. The consistent finite table would extend to a global legal G, contradicting the shared truth. Thus its totality is in Δ. Instantiate it at the actual G outputs in T_spec + Δ. Shape and consistency hold. Opt(G) precludes every improvement certificate, forcing φ*. This proves the axiom. Consequently adjoining just the shared universal sentences with a single G occurrence to T_spec already suffices for all of T_all, even beyond the L₂ target. This comparison concerns the specified language, without additional oracle machine symbols.

## Checks and scope

* Positive nonprovability follows from NoRef₂ for T_spec, and from ¬PB for T_all. In both cases standard P ≠ NP separately excludes a proof of ¬L₂ by standard truth and a legal expansion. There is no inference from separation to either missing premise.
* The circuit representation and k are fixed before e. A circuit has polynomial size in m = |e| for fixed k, with O((m+2)^k) inputs, and the decoder takes linear time in its input length. An external G answer has length ≤ |C|. Its computation is not charged as FP. No native advice, recovery, resets or scheduling are added. Native m = q+1+36q(⌈log₂(q+2)⌉+12), deadline (n+2)² and pair length ≤3n+1 on verified answers are unchanged. The proof uses one G term for PB, and no aggregate simulation.
* Review the distinction between Opt(G) and all true universal facts about G, the role of the extra parameter c, the d=0 case, closure in the expanded cut, and the use of bounded induction at each endpoint. Sources for completeness, compactness and the circuit encoding are in [L1, L3 and L4](logic.md). The finite v1 control and reproduction command in [L3c](cycle5.md) returned baseline OK. It does not check the proof.
* Next falsifiable question. Does T_spec prove every axiom of Δ? An affirmative answer would force PB ⇒ Sel. Exhibiting one standard-true bounded totality missing in a model of T_spec would refute that transfer of axioms, without by itself separating the two criteria for L₂.
