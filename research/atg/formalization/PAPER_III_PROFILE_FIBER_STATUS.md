# Cycle 1054: manuscript Proposition prop:fibercount

Five new Lean modules verify the exact interval-antichain profile
combinatorics and instantiate them in the actual distinct-prime
literal theorem-set grid from `GuardedActualCatalan`. The zero-based
indices i=min right, j=max left correspond to the manuscript's
one-based indices i+1,j+1. The chosen previously established grid has
actual modular resource cuts (1-gridRate(j),gridRate(i)); reversing the
frontier ordering changes their names, not the endpoint count.

* `PaperIIIProfileFiber.lean` (9 theorems): actual endpoint profile
  extrema, existence, uniqueness, all n² pairs attained, and actual
  distinct theorem-set fiber cardinality via native-grid injectivity.
* `PaperIIIProfileSeparated.lean` (6): exact separated cardinality
  (n-i-1+j choose j) when j≤i. The verified bijection removes the forced
  endpoints i,j, obtains two optional sets with equal cardinality,
  takes the complement of the left set, and unions the two disjoint
  pieces. Its image is exactly all j-element subsets of the
  (n-i-1+j)-element domain. This proves the manuscript's binomial
  formula by an equivalent direct combinatorial proof, without a
  separately assumed Vandermonde identity.
* `PaperIIIProfileMasks.lean` (5): exact mask/endpoint equivalence;
  extreme fiber for n≥2 is exactly all interior masks of length n-2,
  by proving the first and last bits must each be (true,true).
  Interior mask count is the already checked Catalan(n-1).
* `PaperIIIProfileDP.lean` (10): exact permitted left/right bit
  conditions, exact nonnegative prefix-balance recursion, accepted
  paths enumeration, disjoint first-step counting, and actual mask
  fiber/cardinality equivalence. The recursive `fiberDP` defines
  the recurrence (not a memoized runtime implementation).
* `PaperIIIProfileActualCounts.lean` (17): lone n=1 extreme handled;
  every next balance bound, ≤4 transitions per state, (n+1)²
  table states and ≤4(n+1)² arithmetic additions for tabulation;
  actual p/q prime-power spectra of every profile, exact separated,
  extreme and general DP theorem-set counts. All generated actual
  theories partition uniquely into exactly n² attained profile
  fibers. No syntactic-axiom-count interpretation.

The combinatorial results apply to any faithful ordered interval
normal-form interpretation; the explicit actual instantiation is
the distinct-prime native grid (baseline zero), not yet the separate
one-prime/general-interpreter K grid. The latter has a previously
checked literal KPointTheory, whose interval grid transfer remains a
separate small task. No proof of unrestricted mixed-prime synergy
or P versus NP follows from this structural result.

All declarations include #print axioms. The full owner replay and
independent replay are recorded separately. Source files are frozen.
