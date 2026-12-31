# X3400 independent ROOT3399 audit

PASS: all three author SHA entries verified. Fresh independent Lean
4.26.0 compilation of literal SearchPrefix3399.lean into separate
/tmp/x3400-root-peer succeeded, using retained actual dependency
objects (SearchBody3379 and PrefixInduct3253). Four printed axiom
audits, zero axiom-free, standard propext/Classical.choice/Quot.sound
only, no sorryAx. Fresh log is byte-identical to author log. No native
control was claimed or required for this source.

Mathematical scope independently checked:
- The literal prefix formula checks static search code, input and full
  history marker/length, exact initial row, shapes through internal k
  and steps strictly before k. The shape and step are the historical
  formulas, correctly transported by the binder renaming. Static code
  statement is local in the environment; its free variables do not
  include k.
- PrefixFull at k=T yields the unmodified historical valid native
  search trace, via the actual searchBody_exact; it does not assert
  existence of the prefix.
- PrefixDExact has the guard k<=T and an actual existential literal
  checker, with the same parameters bound by prefixEnv3253.
  Accordingly expanded_induction applies to the literal PA formula,
  not to an arbitrary external predicate or unrestricted predicate
  collection. In the successor case k+1<=T implies k<T, and the
  prior prefix witness is obtained at k, where the guard is true.
  The premises supply a new actual marked grid and preserve every
  earlier checked row/transition. The existential witness may change.
- Thus searchPrefixTotal is a fully checked conditional construction:
  start supplies a genuine grid for row zero, advance supplies one
  checked successor prefix from any valid prefix with k<T. Neither is
  constructed in this source. Full trace existence without those two
  premises, actual wrapper computation and SAT correctness, runtime,
  and ordinary complexity independence remain unproved here.
  The author note accurately states this restriction. No scope flaw
  identified.

No author file modified. Audit source totals: 4 fresh, 0 free.
