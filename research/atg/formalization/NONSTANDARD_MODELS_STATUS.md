# Actual nonstandard arithmetic and raw-word polynomial cut (kernel-check)

Pinned Lean 4.26.0 and official mathlib4 v4.26.0 commit
2df2f0150c275ad53cb3c90f7c98ec15a56a1a67. No changed project pin, custom mathematical
axiom, sorry or admit. Source: NonstandardArithmetic.lean (18 theorem declarations);
NonstandardStrings.lean (21 theorem declarations). The former uses the actual Mathlib
first-order language and elementary embedding structures. The latter instantiates the
previous shared two-sorted semantics with genuine filtered products and proves the
coordinate and cut lemmas for that precise grammar. Verified in the actual separate
Mathlib environment; reproduce by `bash research/atg/formalization/verify_nonstandard.sh`
after the documented setup. This creates temporary module output, not new root Lake
dependencies.

## Actual elementary arithmetic extension

- `ArithFun`, `ArithRel`, `L`, `natArith`: indexed Mathlib FOL symbols 0,1,+,×,≤ and actual standard Nat interpretation. No axiom of arithmetic assigned by assumption.
- `U` is Mathlib's ultrafilter extending the nontrivial natural atTop filter. `M` is **actual** quotient filter product of Nat factors. `elementary` is a Mathlib elementary embedding Nat↪M via the proved Mathlib Łoś formula theorem. `realizes_true_sentence` uses genuine full first-order truth transfer for this arithmetic signature.
- `infinite` is the quotient of i↦i; it is at least and unequal to each embedded numeral (actual cofinite comparison i>n). `genuine_nonstandard` proves this for every standard Nat.
- This is the ultrapower route to an actual elementary nonstandard extension, not a separate mechanized elementary-diagram constant-extension compactness argument. The element is a real denotation here, rather than a hypothesis naming an unknown nonstandard constant.

## Actual polynomial arithmetic substructure

- `Poly x` means x≤[i↦(i+2)^k] for some ordinary standard exponent k∈Nat. Operations and relations are those of the existing quotient FOL structure; checked representative laws prove closure under + and ×, standard numeral membership and downward closure. `infinite_poly` retains an actual nonstandard number.
- The point `enormous`=[i↦(i+2)^(i+2)] is genuinely outside every fixed standard polynomial bound. `enormous_not_poly` proves strict power growth and properness; no assumption that a model has an exponential-function symbol.
- `P` is an actual Mathlib `L.Substructure M`, not just an unnamed predicate. Constants/operations are closed. `P_initial` proves ambient order-initiality for the substructure embedding, `P_proper` proves not surjective. No claim that P is elementary in M (it is not by this argument).

## Actual two-sorted raw-word system and bounded comprehension

- String sort S is genuine ultrafilter quotient of **finite raw Boolean lists** (possibly trailing zeros); Len is coordinate length and Bit is eventual true lookup with false default outside list. Quotient well-definedness is proved for both. Number sort is M. Definitions `ambient`, `cut` instantiate the shared two-sorted grammar/semantics; cut strings are exactly those with actual Len in Poly. `inclusion` is a checked InitialEmbedding, both sorts injective, relations reflected, length/operations preserved and number initiality verified.
- `bounded_los` is proved by structural induction for every formula in shared pure bounded-number grammar. It evaluates actual quotient representatives, includes string equality/bit, all propositional operations, and both bounded number quantifiers. A witness (or counterexample) in coordinates is chosen under classical choice, and the binder environment identity is proved. This is actual coordinate Los for this grammar, not extra axiomatization of transfer.
- `cut_absoluteness`, `cut_universal_descent` instantiate the previous proofs using actual concrete cut/ambient structures. No hypothesized named-term witness closure is substituted for actual initiality.
- `compSeq` constructs actual raw Boolean lists at every index using List.ofFn of length b_i. Length and bit equivalence are proved. `ambient_comprehension` works for arbitrary quotient parameter valuations: choose representatives, apply actual bounded_los, produce a quotient word of exactly ambient length b with its true bits iff index<b and the given formula holds.
- `cut_comprehension` takes a cut-bound b and arbitrary cut valuations, proves there is a cut string of exactly length b with precisely those bits at all cut numbers. Witness belongs because length=b is in Poly. Its correctness uses the concrete embedding and bounded absoluteness. This is the full bounded-comprehension property for this raw-word grammar, including formulas with arbitrary parameters and nested number bounds.
- `retained_in_cut`, `omitted_not_in_cut` give actual coordinate-word examples: lists of i true bits are retained, lists of (i+2)^(i+2) true bits omitted.

## Exact limitations, including explicit counterexample

The chosen raw-word representation is **not the canonical finite-set string sort in Cook–Nguyen V0**: it permits trailing false bits and separates raw length from the largest true position. `raw_extensionality_counterexample` actually proves the empty list and [false] are distinct but their defaulted memberships at every index coincide. The original axioms' canonical-string lengths/last-bit requirements and extensionality are therefore not established by this ambient model. A genuine canonical trim or finite-set representation, with bounded comprehension witnesses of length *at most* the bound and corresponding canonical axioms, must still be implemented. No inference of V0 or any expanded feasible class model is made here. Also missing: exact full axiom schema and definitional symbols for V0/PV/higher theories, proof calculus and soundness, tagged reduction of two-sorted theory into actual single-sorted Mathlib FOL for compactness of the manuscript-specific omission types, clock/machine/tensor input and witness encodings, and concrete preservation/omission theorems for target statements. An arbitrary actual proper polynomial cut alone does not prove a complexity or geometry independence theorem.

The model is actual, not an assertion of existence encoded as an unproved premise. The next tasks are canonical strings and exact theory correspondence; the present result supplies a concrete core for that work.
