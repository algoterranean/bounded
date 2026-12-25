# P806 — Revised PMM manuscript, augmented hierarchy, and PDF verification

**Outcome:** Applied the independently reviewed [P793](cycle793.md) changes and the independently audited [L799](../L/cycle799.md) extension ([X801](../X/cycle801.md)) to a separate manuscript. Produced a 21-page, locally compiled PDF. The original manuscript and original PDF are retained unchanged. Nothing externally submitted.

- [Revised LaTeX source](../../manuscripts/PMM_Trace_Independence_Rev806.tex)
- [Revised rendered PDF](../../manuscripts/PMM_Trace_Independence_Rev806.pdf)
- [Original source](../../manuscripts/PMM_Trace_Independence.tex)
- [P793 proposed revision](../../manuscripts/PMM_E316_P793_revision_notes.md)

## Changes and audit

### 1. Switching proof and prior art

The exact number of delimiter choices is now proved within the simultaneous switching decoder. If m≤rs is the total number of retained layer positions over s lists, the list-length vector can be chosen in binom(m+s−1,s−1) ways and the entries in at most k^m ways. Since k≥1, the sum over m is bounded by

    (Jr)^s k^(rs) binom(rs+s,s) ≤ (2Jr)^s(2k)^(rs).

This makes C1=2 a valid absolute advice constant and leaves the subsequent incidence proof intact. The child-index factor is part of the existing count, not an additional hidden exponential. The choice of the first surviving term of that child and the cross-family independence/progress mechanism have not been altered.

The manuscript now states explicitly that the general simultaneous evaluation of inputs to arbitrary oracle gates was already proved in the CHOPRS regular bit-restriction framework, Lemma 56. The contribution is the matching-promise adaptation on BIP's restriction distribution, not generic oracle locality or a wholly novel switching technique. The contrast to executing J separate BIP trees is explicit: a factor J in query height can exceed the number k of matching layers. The earlier Pich comparison, and the lack of any literature-priority assertion, are preserved.

### 2. Small-power fan-in corollary

Corollary 3.1 states: given fixed depth D≥1 and fixed size exponent c, there exists epsilon(c,D)>0 such that the PMM obstruction holds even with arbitrary Boolean gates of fan-in at most N^epsilon. The proof selects epsilon≤min_{i<D} delta_i/16 in the existing all-pairs restriction recurrence. The oracle factor is N_i^(1/16+o(1)), the fixed logarithmic factor at most N_i^(1/16), and ell_i^(r_i+1)≤N_i^1/4. Thus the switching bound's base is at most N_i^(-5/8+o(1)), still eventually ≤N_i^-1/2. The remaining recurrence, union bounds, and final matching swap are unchanged.

This corollary is not a new proof for arbitrary polynomial fan-in; epsilon depends on both c and D. The text explicitly prevents extrapolation from a fixed small power to an arithmetic witness class whose proof-dependent c,D vary. The original subpower gate condition remains the uniform arithmetic application.

### 3. Separate augmented hierarchy (Section 7)

Theorem 7.1 includes a complete paper-level proof of the strict augmented hierarchy verified in L799/X801:

    A_alpha = T_alpha + U,
    A_* = union proper rational A_alpha,
    S = V0 + U + all specified separate fixed-machine subpower prefix grants,
    A_1 = TV0 + U.

U is the standard true universal closure of pure bounded-number formulas, with no existential string choices. The inclusion A_*⊆S follows by a maximum guarded interpreter prefix at each fixed rational index; U gives the graph facts and bounded truncation supplies the original guarded prefix. S⊆A_1 follows via explicit polynomially bounded time graphs and supplied-time TV0 trace recursion. Neither direction mistakes standard subpower asymptotics for an internal theorem.

Lower strictness is exhibited by the explicit maximal graph f(n)=max{t≤n : bl(t)·bl(bl(n))≤bl(n)} (n≥1), asymptotic exp(Theta(log n/loglog n)), a subpower demand outgrowing every fixed stretched-log exponent below one. The chosen parity-program trace exposes parity on floor((f(n)−1)/24) freely varying blocks, violating any fixed proper stretched-log hull's approximate parity degree. The S-upper strictness follows because its full subpower hull would, from a full parity witness, yield degree x^o(1)=o(sqrt(x)), contradiction. Thus A_*⊊S⊊A_1, with no density assertion about these extra intervals. E316 proves the fixed-quadratic Lplus nonproof in S and consequently the proper stages and A_*.

A clearly separated **verified-acceptance comparison** gives the exact supplied capped clock, actual early terminal search/decision record, and positive SAT verification semantics; it cites the independent native KPT and decision wrapper companion work rather than pretending to derive those statements from graph switching. Under P≠NP, the three exact statements are individually independent throughout the proper augmented chain and S, while only the two acceptance negatives have established independence at A_1. The source attributes the broad acceptance result to the earlier Schlesinger formalization of a Sazonov countermodel; no priority claim. Crucially, it spells out why ordinary total-correct decision implies the positive-acceptance specification, so negation gives the wrong direction for a total-correctness nonproof transfer. It does not claim a joint countermodel, conventional total decision nonproof, PV1 fixed quadratic nonproof, or fixed quadratic endpoint independence.

### 4. Render / integrity

Tectonic's default cache and pdfLaTeX's default TEXMF tree were read-only, and the preinstalled TeX distribution lacked generated format/font-map state. The required local resources were available. Constructed the LaTeX format, Metafont base, and needed font map/cache in writable temporary storage using the existing system TeX files, then completed repeated local pdfLaTeX runs until stable. Final run reported no undefined references, citation warnings, overfull-box warnings, or LaTeX errors. PDF metadata verifies 21 letter-size pages, 353917 bytes. Extracted text verified the new Corollary 3.1, Theorem 7.1, separate comparison and caveat. Intermediate build files removed from manuscript directory; source and PDF retained. No toolchain dependencies fetched, no external submission.

Final SHA-256:

- Original source: `b7d0b6fc04d7c8ef305e02ca82437e02c51a569eb98f9a2b1c1f0c8101248e88` (unchanged from before revision).
- Revised source: `e20a891a32f5cde1499818be0dd8a09fa975e1bdee8a003dffa9ff42cabca277`.
- Revised PDF: `edffba00679b6a4ffdee2d11cf1a0684c3a34115d7366c2a7dda7381abbf56c9`.

## Editorial recommendation

The title and primary result should remain the fixed-quadratic positive trace theorem and matching-preserving circuit obstruction. The 21-page revision can be circulated privately for human proof and literature review. The augmented chain strengthens the same E316 contribution; the ordinary acceptance comparison is supplementary, relies on explicitly separate results, and has earlier overlapping public work. Before external submission, replace or formally package the unpublished companion references if the acceptance comparison is retained, and complete the usual independent human referee-level audit of all native checker/compiler statements. This revision is not a newly mechanized proof or a claim of publication acceptance.
