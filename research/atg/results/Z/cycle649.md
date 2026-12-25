# Z649 — independent first-order PRA/Ackermann clock audit

**Verdict:** PASS for this precise new formulation in classical first-order PRA in its full primitive-recursive language. This is not an IΣ₁, PA or arbitrary standard-equivalence transfer.

## Source and proof-sensitive theory

Jeremy Avigad's [primitive recursive arithmetic slides, p.13](https://www.andrew.cmu.edu/user/avigad/Talks/asl04.pdf#page=13) state the presentation of PRA by defining equations for the primitive-recursive (PR) functions and quantifier-free induction; distinguish its first-order and quantifier-free presentations. The current claim concerns the former, a classical first-order theory which can state Π₃ sentences.

A genuinely universal first-order presentation is obtained as follows. For each quantifier-free A(x,p) in the PR language choose its PR Boolean characteristic function, represented by its expression built from PR equality tests and Boolean operations. The equality-test characterization follows by ordinary open induction on its recursive definitions; propositional composition then yields A equivalence. Define a PR function f_A(n,p) by

    f_A(0,p)=0;
    f_A(n+1,p)=if A(n,p) and not A(n+1,p) then n else f_A(n,p).

Replace the corresponding induction axiom by the universal closure of the following open formula:
    
    A(0,p) and not A(n,p)
       => f_A(n,p)<n and A(f_A(n,p),p) and not A(f_A(n,p)+1,p).

PRA proves this by open induction on n. Base vacuous. For step assume A(0) and not A(n+1). If A(n), the update chooses n, which is a transition. Otherwise the previous invariant supplies f_A(n), and the update retains it. Exact inequality persists. All tests, f, and < have PR definitions. Conversely if A(0) and universal successor step hold, this transition would contradict the step instantiated at f_A(n), so A(n) always holds. Thus the universal schema and ordinary induction scheme mutually imply one another over the common PR defining language. If the base presentation has the nonzero-predecessor axiom as existential, its PR predecessor function makes it explicitly universal; this is derived by open induction. Logical equality axioms universal as usual. No arbitrary Skolem functions, no additional unbounded-induction schema. This is a conservative presentation (indeed equivalent in the full PR language), not just a conservation statement about Π₂.

Ordinary Herbrand/KPT finite witnessing therefore applies to ∀x∃y∀z A(x,y,z) with A open. The finitely many witness terms have PR interpretations. Primary KPT source: [Krajíček–Pudlák–Takeuti 1991 Theorem A](https://www.karlin.mff.cuni.cz/~krajicek/kpt.pdf#page=3), or [Buss survey Theorem 21](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/marktoberdorf95/paper.pdf#page=20). Indeed same argument covers any standard-sound purely universal theory in the PR language, including adjoining all true universal PR sentences, since its finite Herbrand terms still evaluate PR.

## Exact Ackermann comparator

Reference exact recurrence and domination: [Ernst Mayr lecture, Majorization Lemma p.5](https://math.colorado.edu/~mayr/teaching/math6010spring21/class13.pdf#page=5) proves for every PR f a row index M with f(x)<A(M,max x), for recurrence A(0,n)=n+1, A(k+1,0)=A(k,1), A(k+1,n+1)=A(k,A(k+1,n)); [CMU CMU-hosted textbook Theorem 8.1.1 and Lemmas 8.1.14–16](https://www.cs.cmu.edu/~cdm/resources/main-fund.pdf#page=253) confirms same recurrence, strict row monotonicity and domination. Hence A(m,m)>p(m) for all m≥M for any fixed PR unary bound p. This is a standard-model growth fact; no proof of Ackermann totality in PRA is needed.

For supplied binary/marked input strings D,T with m=|D|, τ=|T|≥1, set cap τ. Fill table rows k=0,...,m, columns j=0,...,τ:
    
    Q(0,j)=min(τ,j+1)
    Q(k+1,0)=Q(k,1)
    Q(k+1,j+1)=Q(k,Q(k+1,j)).
    
Induction proves Q(k,j)=min(τ,A(k,j)). In the recurrence, if actual inner value z≥τ, then A(k,z)≥z+1≥τ and A(k,τ)≥τ too, so replacing the inner argument by τ preserves capped output. Otherwise exact z retained. For τ=1, every entry is 1, including column1. The selected exponent cap q=Q(m,min(m,τ)) equals min(τ,A(m,m)); if m≥τ use A(m,x)≥x+1. Compute Within(a,m,τ) iff min(τ,a^q)=τ by binary repeated-squaring with capped multiplication. Same saturation reasoning for a≥2 gives equivalence τ≤a^{A(m,m)}. The table has O((m+1)(τ+1)) entries of O(log(τ+1)) bits; even naive Turing tape indexing costs polynomial in the two supplied string lengths. There is no appeal to Ackermann values or witnesses as actual outputs. If using binary elapsed τ, require prior guard τ≤supplied complete trace extent or use unary T; otherwise the algorithm is not uniformly FP in binary input size.

Define the single sentence in full PR language using the genuine Boolean characteristic function of the entire FP matrix:
    
    ∀ E,D ∃ Y ∀ T,Z [
      Good(Y) and
      ((|T|≥1 and Within(n(Y)+2,|D|,|T|)
         and Trace_|T|(E,Y,Z)) => not Succ_|T|(E,Y,Z)) ].
    
All marked native record checks and the exact comparator are PR (indeed FP in supplied string lengths); the characteristic term is open. No claim equivalent to arbitrary arithmetical encoding in PRA. For fixed standard m the clock (n+2)^{A(m,m)} is an ordinary polynomial, and these clocks are cofinal. Thus standard truth iff P≠NP by the already audited PI218 argument, checking actual own-output assignment on positive CNFs rather than requiring supplied witness equality.

## No hidden unbounded runtime in diagonal

Suppose a proof supplies fixed finite PR terms f_j(E,D,replies earlier). Structural recursion on each fixed PR expression gives a deterministic evaluator with PR bound on runtime and output numeric value in the actual numeric inputs. In a primitive-recursion clause h(x+1)=g(x,h(x),p), simultaneously recurse on the current output and cumulative evaluation costs of g and overheads; all are PR. Composition similarly. A uniform evaluator over arbitrary PR program descriptions would not be PR, but is not required: finite proof selects finitely many fixed evaluators, with constants allowed to depend on proof.

Select canonical D whose value is 2^{m-1} (m≥1), so its binary length m and numeric value are PR in m. Fixed legal native compiler C(s,s,D) gives actual code E_D, size and numeric value PR as well. Its program calculates genuine own marked code and sequentially evaluates the witness terms on earlier canonical replies. Match a valid candidate raw F: output genuine supplied assignment and terminate before computing that candidate's own counterreply. For a mismatching valid candidate simulate actual E_D on its raw F until acceptance and construct actual unary elapsed representative and full row trace; malformed Good yields fixed dummy reply.

Proof of PR growth is not a claim that arbitrary execution-to-halting is PR. At stage i, previous canonical replies are already PR functions of m by induction. Evaluate current fixed term to get Y_i, PR; on its raw F_i the actual E_D run only recomputes self code, already defined previous candidate/reply computations, and checks current match (or matches an earlier duplicate). Thus its actual acceptance time is bounded by some PR function of m: each finitely many earlier recomputations is bounded with previous PR time, trace size, numeric values, and interpreter overhead, plus current candidate calculation. Its reply may be computed by bounded simulation through this PR time bound, using a PR first-acceptance selector; this establishes PR for the reply and for cumulative bound, independently of whether actual clock fits. The actual program need not know this bounding function. Marked record sizes and numeric encodings are bounded by PR functions of m, even when converting lengths to binary numeric values (at most exponentiation). Induction terminates at proof-fixed k; no variable-depth recursive evaluation or global halting oracle is asserted.

Consequently every actual successful candidate time is ≤ a single PR p(m). Choose standard m with A(m,m)>p(m) after fixing proof and native program. Then every Good candidate refuted by its actual unary elapsed and trace tuple since a≥2. Bad candidates fail Good. All KPT disjuncts fail, impossible. Soundness gives the reverse nonproof conditional on P≠NP. Exact sentence is thus independent of PRA assuming P≠NP, with unconditional nonproof in PRA regardless of that assumption.

## Decision and stronger-theory caveats

The certificate-enriched decision variant of D632 and actual raw F-only Π₄ decision variant of D640 use the same growth argument for finitely many calls if D640's Herbrand DAG is used, not a Π₃ witnessing theorem incorrectly applied to Π₄. The latter has fixed syntactic universal query DAG after Skolemizing the negation; response to each new formula is the actual correct SAT label with a witness if YES, obtained by ordinary exhaustive brute force (PR in formula's numeric/length encoding). Input matching program returns that label and trace replies are PR by the same stage induction. Repeated queries must use same canonical reply. This is a distinct Π₄ sentence, not the ordinary explicit-degree decision formulation.

Primary Joosten [Two Proofs of Parsons' Theorem, p.1](https://www.phil.uu.nl/ozsl/articles/joosten01.pdf#page=1): conservation of IΣ₁ over PRA is Π₂, not a theorem permitting this general Π₃ or Π₄ prefix. Therefore no IΣ₁/PA/ZFC extension follows from provably-total function classes, even though IΣ₁ shares PRA's Π₂ strength. One would need a genuinely adequate higher alternating witness principle, or other direct proof. The old tower-indexed bounded arithmetic theorem also does not automatically extend to PRA: its canonical witness runtime may be Ackermann-row-high whereas tower height rate is itself PR; diagonal requires the new faster cofinal degree family. No claim that weak arithmetic proves equivalence between these clock syntaxes or ordinary P≠NP, no priority claim, no full machine verification.

