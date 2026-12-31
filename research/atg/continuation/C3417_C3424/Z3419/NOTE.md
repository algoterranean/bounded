# Z3419 — actual different-horizon search row uniqueness

**Fully checked** theorem `searchCropTraceUnique3419`: in any literal
PA model let W be a complete genuine SearchPrefix3399 at horizon T
and V another complete genuine SearchPrefix3399 at horizon Z, with
Z≤T and same actual physical code e, marked raw input F, and q,b,n.
Then at every internal row i≤Z, SearchCropSame3419 holds. This is
field correspondence across the **different physical row widths**,
not equality of integer/word encodings: at the smaller horizon V
and the larger W, state/input fields agree everywhere, both work
head and both cell-bit fields agree at all retained p≤Z, and output
length and every retained output payload bit agree.

Proof components:
- CropFields3419 (5): exact relation, head and output count bounds
  by internal time, output payload zero beyond Z whenever i≤Z,
  actual cropped sShape and literal dynInitial transfer.
- CropUniqueFields3419 (4): both actual rank tables yield identical
  selected destination via rankCopies3237 and rankInject3229; same
  input trit and action yield same move; all retained work cells
  and heads coincide. Large current head stays inside Z by shape.
- CropUniqueOut3419 (1): one-hot lengths match, same action append
  or silent gives same successor count, earlier bits copied, emitted
  bit equal, remaining tail zero in each original shape.
- CropStepUnique3419 (3): old state/input/work reads select same
  physical row; live branch uses the above; terminal branch composes
  each actual freeze over its own literal physical row width, not
  a shared-frame assumption or synthetically relabeled trace.
- CropEq3419 (2): literal historical old-language formula with two
  horizon terms for corresponding actual fields; trueChecker3157
  translates it to exact DFormula guarded i≤Z.
- CropTraceUnique3419 (2): genuine initial shape and initial zero
  frame produce base row equality, RankLocal extracted from each
  actual static, and expanded_induction applies to the literal
  guarded formula. Both actual steps at each i<Z imply successor
  equality. No assumed cross-horizon comparison, no arbitrary external
  induction predicate.

This lets D3420 construct a complete shorter genuine history by existing
ROOT3415 totality and obtain exact original field agreement at every
shared row, including when Z is the first terminal index. It does not
itself establish the first-terminal selector or original Q acceptance.
It is field correspondence (not whole raw word equality, nor a statement
that arbitrary cropped malformed grids satisfy every transition).
Wrapper semantics/runtime and ordinary P vs NP independence are
separate. Output tails beyond the cut zero in larger actual history
proved above. All-model blank work tail beyond cut is separate.

Native controls: 80 actual serialized/parsed search machines and every
cut Z≤T, 714 full-history pairs, 3704 shared row comparisons, 256,377
retained exact bits and 86,408 zero discarded tail bits. Construct small
and large histories independently with native Machine.step and compare
the smaller exact marked raw word to direct field crop of larger.
Finite native fixtures supplement, do not replace, arbitrary-model
Lean theorem.

Pinned Lean 4.26.0 17 new principal prints across six modules,
zero axiom-free, standard axioms only, no sorryAx/errors. One unused
variable warning (hz) only. Replay script creates fresh object output
against exact retained historical/research dependencies. Source/log
manifest and source-local checked recovery object hashes separate.
