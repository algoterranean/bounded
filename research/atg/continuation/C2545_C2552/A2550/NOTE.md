# A2550 — Global short summaries are compatible with local-bit Herbrand countermodels

**Status:** enlarged explicit term-language restriction under which the genuine circuit-prefix range-avoidance sentence is unprovable in any true universal theory. Arbitrarily nonlocal *short-output* functions are allowed, and even long outputs may depend on globally computed compact metadata. This remains a restricted universal-language theorem, not full PV₁ or Oliveira 5.3. Six Lean component checks and actual circuit controls. No push.

## 1. Summary-local symbols: exact semantic condition

A2542's bit-local primitive had polynomial-length output and polylog-time output-length / indexed-bit procedures using random-access oracles for actual argument bits. This unnecessarily excluded globally dependent scalar functions, which can be computed once on fixed actual arguments and hardwired before a Teacher compiles the indexed bit function.

For a fixed arity word-function symbol f, total argument size N+2, require:
1. Output size ≤poly(N+2) with fixed symbol-dependent exponent.
2. For each actual tuple x there is a specific finite **summary** d_f(x) of length at most polylog(N+2) (or (N+2)^{o(1)} in a stronger subpolynomial variant). Computing d_f(x) may inspect all actual words and take arbitrary time. For a uniform effective Teacher require d_f to be FP on full actual words. For the existential Herbrand argument even an arbitrary total noncomputable summary function is permitted.
3. A fixed **local decoder** takes argument lengths and summary length, random-access bit oracles for arguments and d_f(x), and requested output index; computes output length in binary and any output bit in polylog(N+2) time (or (N+2)^{o(1)} in stronger variant). Query addressing and every local step paid. Correct on all actual x with their summaries. The summary is one shared object for the entire output, not a new arbitrary oracle call depending on output index.

Call this a globally summarized-local word symbol. Equivalently the summary may contain a short explicit bit-query circuit/program describing instance-specific indexed output operations, if a fixed local interpreter evaluates that paid small program in stated time with argument-bit oracles. Such a globally chosen decoder is allowance beyond a fixed local wire pattern. It cannot merely be a short high-level description of an expensive global computation to be performed separately for each output bit.

### Examples and strict extension

- Any fixed polylog-/subpoly-length-output function of full tuples, however globally dependent, meets the condition by taking its actual output as d and returning d's bit/length. FP examples: equality, global OR/parity, population count, weighted checksum, bounded-output hash, global search returning only a short index, tests of arbitrary polynomial-time properties. In fact **every total Boolean-output function** can be included even if noncomputable (e.g. actual SAT decision bit) in the existential theorem. This stronger permission does not assume P=NP or FP SAT decision.
- A long output may have a locally computed decoder depending on globally selected short data: globally choose among actual argument words; apply a shift/index permutation described by short metadata; return a long repeated pattern based on full-input digest; use local rules determined by globally computed compact description; a short list of sparse edits/intervals in metadata with paid local lookup. Long outputs are not required globally constant, sparse, or low-rank.
- All A2542 bit-local symbols are included with empty summary. Extension is strict: global OR on arbitrary long word needs every input bit in all-zero case for deterministic bit-query algorithm, yet is a legitimate one-bit short summary.
- This is NOT closure under arbitrary polynomial-time long-output maps, or iterating arbitrary global scalar queries a polynomial number of times on index-dependent inputs. E.g. a primitive g(x) emitting the answers to a globally hard Boolean test on every indexed derived input may produce an uncompressible long word. A scalar test symbol returning one bit does not make g summarized-local without independently supplied compact shared metadata and paid decoder. Similarly a Boolean SAT oracle symbol does not give arbitrary SAT witness search as one admissible term. A language closed under all polynomial-time oracle computations need not satisfy this restriction.

## 2. Exact finite-subtree normalization

Fix a finite actual term tree with base arguments of size polynomial in n, each with compact indexed bit circuit (polylog(n), or n^{o(1)} in corresponding class). Evaluate each node at these actual arguments; outputs stay polynomially bounded in n by fixed polynomial composition. At each node:
- compute or choose the actual summary d_f on actual child values;
- hardwire that **single** polylog/subpoly-length word and length as compact ROM/constant data, with actual child lengths;
- compile local decoder's requested-bit computation to Boolean circuit using prior-established child bit circuits and summary lookup.

Equivalently implement fixed term bit oracle by recursively serving each primitive decoder's polylog/subpoly queries, never recomputing global summary for each queried output bit. A finite term tree has finitely many summaries (sharing allowed but unnecessary). Standard deterministic bounded random-access machine simulation to fan-in-two Boolean gates costs fixed polynomial in local runtime, address widths and supplied bit-decoder sizes. Fixed finite composition preserves polylog(n) (or n^{o(1)}) bit-circuit size. Index width O(log n), actual lengths binary constants O(log n). Charge actual summary storage/local decoder circuitry, not time spent obtaining hardwired result.

This is closure under finite term composition on **compact actual inputs**, not a claim of uniform compact decoding of arbitrary arguments without their bit oracles. It suffices for Herbrand: the extracted term tree is fixed and actual arguments fixed after earlier Teacher choices. No compact summary need be internally proved total or feasible by object theory; external standard-model choices suffice. Lean checks generic finite-term compactness induction with separate short, local, summarized nodes and exact once-computed summary substitution, not full asymptotic circuit compiler.

If all summaries FP, Teacher can uniformly produce compact replies: materialize actual child words (all poly size), run global summaries once per node, construct compact requested-bit circuit using those constants. Total actual time polynomial in n for fixed term tree (not necessarily polylog); no hardwiring whole huge proposal table, only compact metadata and actual small prior codes. If arbitrary total summaries allowed, no uniform computability claim; Herbrand contradiction needs existence of actual compact circuits for fixed resulting words.

### Further source-sensitive scope

Can also apply when primitive not globally summarized-local but actual evaluated subtree output along finitely constructed histories is known to have compact decoder (or is short) for unbounded n. Hardwire/plug in actual decoder at that node. Every relevant subtree, fresh Skolem argument and actual equality must be handled; this is semantic conditional proof-source variant, not blanket classification.

For fixed finite source and gate exponent k, summaries length O(n^ε) sometimes allowed: hardwired ROM and finite polynomial unrolling yield final bit-circuit exponent at most some source-dependent D·ε (plus polylog), so εD<k leaves budget. D grows with actual term depth and decoder overhead; no universally fixed positive ε handles all finite proofs. Subpolynomial size avoids dependence for every fixed source. A short Kolmogorov description alone not sufficient without paid bit decoder.

## 3. Strengthened actual universal-theory theorem

Use literal A2542/ROOT2527 truth-table-prefix generator. Fixed k≥1, large n, legal circuits ≤S=n^k fan-in-two gates, first M=n^{k+1}≤2^n lex prefix. Inputs use low ℓ=ceil(log₂ M)=O(log n) bits. Circuit codes O(S log(n+S)) bits<M, so proper range (guard small n). Let a be designated unary length witness n=|a|; Target(a,y) says valid M-bit target; Hit_k(a,c,y) actual equality with literal prefix of legal circuit code. Relation symbols, not silently callable word-valued output oracles. Arbitrary extra relations permitted.

**Theorem:** In the first-order word language with every function symbol globally summarized-local (polylog or subpolynomial variant), any set T of standard-true universal sentences in its fixed interpretation fails to prove genuine missing-prefix assertion

    ∀a ∃y ∀c [Target(a,y) ∧ ¬Hit_k(a,c,y)]

with harmless large-n/length guard. Genuine true circuit-range statement is independent of these restricted true universal theories. The theorem permits arbitrarily many globally nonlocal short-output symbols; any one proof uses finitely many appearances. No requirement that primitive short-result bits themselves be local.

**Proof:** As in A2542, assume a proof, negate at fresh A, Skolemize with fresh function f(y). T plus universally quantified negated matrix

    ¬(Target(A,y) ∧ ¬Hit_k(A,f(y),y))

is inconsistent. Herbrand gives finite inconsistent set of ground instances, including equality/congruence as needed. Evaluate in actual standard word structure, A=1^n for sufficiently large n. Traverse finite f-applications inside-out. Each argument word y is a fixed original-language term of A, constants and earlier replies; §2 normalization yields compact bit-index circuit for actual y. If Target fails, choose any simple legal compact c. If valid, take compact circuit on literal low ℓ index bits (ignore higher bits) computing every bit y_j; pad regularly if necessary, choose **actual circuit code c** for f(y). Polylog/subpoly gate count and finite source ensure all codes fit S eventually. Memoize by actual word equality, not merely same prefix: repeated equal y gets exactly same c. All prior codes stay compact. Arbitrary global summaries may inspect every literal byte of actual code; summary values computed/chosen on those actual words. Distinct codes of identical output need not have identical summaries. Interpret f arbitrarily on other words. Every ground T instance true in actual standard structure; every negated matrix instance true by valid-target hit or invalid target guard. Equality holds because actual memo defines single function. Contradiction. Standard truth of T essential; not claim about arbitrary nonstandard universal axioms.

In KPT terms any fixed finite source using these symbols is defeated by compact literal replies on actual reached history. Need not internally prove summary computation or use bit-local time for global computation. If FP summaries, ordinary FP Teacher on this restricted class; otherwise existentially valid Herbrand contradiction. Relation symbols may be arbitrary but no word-producing oracle access from term except admitted summary-local functions. Even true SAT decision bit output permitted as single symbol, not arbitrary iteration into long witness word.

## 4. Oliveira 5.3 relevance and limits

See [Oliveira, Thm.5.16/OP5.3](https://arxiv.org/html/2504.04416v1#Thmtheorem5.16) connecting hypothetical PV proof of SAT solver correctness to dWPHP. This theorem excludes larger Herbrand/KPT source class with arbitrary global Boolean decisions and compact global metadata. It isolates missing operation: primitive producing long output whose bit circuit not compact/not locally derivable from compact arguments plus compact shared metadata, or iteration/inference yielding such terms.

Full PV₁ contains all FP symbols incl arbitrary long-output functions, and actual proof/witness source not normalized to this restricted language. Availability of an arbitrary short-result test cannot justify whole adaptive long-output search primitive. Nor prove arbitrary EF lower bounds, Oliveira all-h hypothesis, standard P vs NP independence. Can combine with A2534 persistent paid residual transformations on actual reached histories, no general normalization yet. [ITCS 2026 demi-bits/KPT paper](https://drops.dagstuhl.de/storage/00lipics/lipics-vol362-itcs2026/html/LIPIcs.ITCS.2026.111/LIPIcs.ITCS.2026.111.html), Thm.22 KPT and Thm.7 round-vs-generator limitation, primary prior art; restricted source theorem does not circumvent all-proof-system pseudo-surjectivity obstruction. Herbrand and finite circuit composition classical, no novelty priority claim. Project contribution explicit strengthened compact-summary source criterion and literal TT Teacher.

## 5. Verification

- SummaryTerms.lean pinned Lean 4.26.0: 6 printed audits, 3 axiom-free no sorryAx. Finite syntax atom/short/loc/summarized, semantic compactness closure, exact hardwired actual summary substitution and bit lookup, local cost arithmetic/memo equality preservation. Complete Herbrand theorem, circuit compiler and asymptotic proof external.
- controls.py reuses literal historical ROOT2527 parser and actual A2542 compact history-ROM builder. Global parity/ones count/weighted checksum and SHA256 digest scan **entire actual previous gate code word**, also compute global summary of preceding term's full proposed word; long proposals use local digest-pattern decoding and actual code-bit queries. Genuine global dependence, not A2542 pure local condition. Independent Student bit evaluation vs Teacher compile computed actual metadata and history-ROM gates, not whole table. For n=10,16,19 and prefixes 32,64,128, five rounds give **1,120 exact literal proposal/preimage checks** and 3 actual repeated-word memo replies. Additional 233 controls establish global parity/count sensitivity to far-away bits and literal padded-code versions with same output but changed global summary. Gate sizes in controls.log.
- No commits or pushes, no new ordinary P vs NP independence theorem.
