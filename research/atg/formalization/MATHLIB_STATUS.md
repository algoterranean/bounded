# Actual model theory library availability (Lean 4.26.0)

Separate checkout of **official** mathlib4 tag v4.26.0 at revision
`2df2f0150c275ad53cb3c90f7c98ec15a56a1a67`. Its own lean-toolchain exactly matches
the existing PNP project: `leanprover/lean4:v4.26.0`.
The root Lake manifest and dependencies are untouched.

Source: [Mathlib.ModelTheory.Ultraproducts](https://github.com/leanprover-community/mathlib4/blob/v4.26.0/Mathlib/ModelTheory/Ultraproducts.lean);
[Mathlib.ModelTheory.Satisfiability](https://github.com/leanprover-community/mathlib4/blob/v4.26.0/Mathlib/ModelTheory/Satisfiability.lean).
These are real proved library theorems, not introduced mathematical axioms.

- `FirstOrder.Language.Ultraproduct.sentence_realize`: Łoś's theorem, ambient ultraproduct sentence truth iff truth in factors on an ultrafilter-large index set.
- `FirstOrder.Language.Theory.isSatisfiable_iff_isFinitelySatisfiable`: first-order compactness for a theory in Mathlib's single sorted language.
- `FirstOrder.Language.Theory.isSatisfiable_directed_union_iff`: satisfiability of a directed union iff all its component theories are satisfiable.
- At source tag, the compactness proof explicitly builds the ultraproduct over finite subtheories, using an ultrafilter extending atTop, and applies Łoś.

`MathlibModelTheorySmoke.lean` imports the actual Satisfiability module (transitively Ultraproducts),
checks all three declarations, and proves two generic uses of real compactness: any theory whose finite
subsets are satisfiable is satisfiable, and a monotone sequence of satisfiable theories has satisfiable union.
Pinned compilation **exit 0** after fixing explicit namespace qualification for coercions. All printed
axioms are Lean foundations `propext`, `Classical.choice`, `Quot.sound`, not `sorryAx`.

Reproducibility: first install Lean with `install-lean426.sh`, then run `install-mathlib426.sh`. Both
scripts are separate, use the workspace installation, and do not edit the root project settings.
The Mathlib setup checks exact commit and compiler pin, downloads only the two target modules and
transitive required cache artifacts using the official project cache (963 downloaded and unpacked
successfully here), then runs the smoke file. First invocation failed because the default
/home/agent/.cache/mathlib was read-only; setting `MATHLIB_CACHE_DIR` to the workspace's
.local/mathlib/cache resolves it and uses only writable local storage.

Local source/caches are under `.local/mathlib`; source and cache require network after a fresh cloud
reset, including pinned auxiliary repositories and the cache executable's official leantar release.
Do not archive the source checkout, compiler distribution, or compiled dependency cache as part
of the three manuscripts; save only our source/script/status files. The Mathlib project has its own
Lake environment for imports.

Important unproved bridges: standard two-sorted syntax/model translation into a single-sorted
first-order language with type tags, relativized quantifiers and closure/disjointness axioms; actual
arithmetic-language and V0/PV axiom schema encoding; concrete finite satisfiability of the exact
omission theories and actual nonstandard cut construction; first-order derivability/proof
system connection to the manuscript's independence assertions. The generic library theorem does
not establish those hypotheses. No actual intended arithmetic model has been constructed.
