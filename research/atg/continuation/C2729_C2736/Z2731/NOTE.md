# Z2731 — Why standard computational arguments do not automatically buy ordinary EF/SAT independence

**Scope.** Original Oliveira 5.14/5.15 and conventional NP versus coNP. No BRCP variants. This cycle checked a potentially credible named cryptographic route, rather than adding an arbitrary stronger immunity postulate. It establishes concrete transfer conditions and barriers, **not** a new unconditional nonproof of Oliveira 5.14/5.15 or an unconditional ordinary separation independence theorem.

## 1. Prior theorem and precise restriction

Lijie Chen, Ron D. Rothblum, and Roei Tell, *Fiat–Shamir in the Plain Model from Derandomization*, [ECCC TR24-116, rev. 1](https://eccc.weizmann.ac.il/report/2024/116/revision/1/) ([PDF, §4.2](https://eccc.weizmann.ac.il/report/2024/116/revision/1/download/#page=43)), particularly Theorems 1.5 and 4.8, derive a conditional bounded-arithmetic unprovability consequence from computationally sound arguments built under their stated uniform hardness assumptions. Use their precise assumption and their randomized KPT theorem; merely a generic OWF, NP≠coNP, or PH noncollapse does NOT justify substituting the premise.

Important distinction: the formal statement studied in their §4.2 has a **LogLog length restriction**. In schematic notation for a fixed machine M and verifier V:
\[
\exists n_0\in\mathrm{LogLog}\ \forall n\in\mathrm{LogLog},n>n_0\ \forall x\in\{0,1\}^n:
 (M(x)=1\Rightarrow\exists y\ V(x,y)=1)
 \wedge(M(x)=0\Rightarrow\forall y\ V(x,y)=0),
\]
with the actual polynomial proof-length cap and a paid bounded encoding of exponential M simulation. Here M may run in linear space. The theorem is not already a theorem about the ordinary, unrestricted NP=PSPACE or NP=coNP sentence (and certainly is not about EF).

Completeness on honest inputs and computational soundness against designated efficient uniform adversaries differ fundamentally from information-theoretic soundness on every accepted transcript. Below are precise places this distinction matters.

## 2. A sufficient length-cut transfer, and the missing payment

Work externally in a nonstandard model M whose number/word structure and standard FP operations are interpreted, and whose internal truth predicate for the fixed exhaustive Boolean tautology algorithm agrees with ordinary bounded assignment truth. Let J be its downward length cut. Define externally
`I={n: (n+2)^k∈J for every standard k≥0}`.
The elementary bounds for addition and multiplication show I is downward closed and +/* closed. For example (a+b+2)≤(max(a,b)+2)^2; similarly ab+2≤(max(a,b)+2)^2. The same fixed-power domination gives closure of the word-length cut under each standard FP operation with its standard polynomial output bound, provided the ambient interpretation has those bounds. I contains standard lengths whenever J does.

Suppose the following conditions actually hold:
1. There is a nonstandard cutoff a **in I**, not merely a∈J, such that the verifier agrees with exhaustive bounded tautology truth for every formula of length n>a in J, with fixed exterior polynomial proof cap.
2. The initial word-length restriction H of M to lengths I is an LPV substructure, with inherited bounded-formula absoluteness (and the ambient model satisfies the desired S2¹ axioms).
3. Usual literal neutral padding is interpreted in H: padding a formula to length above a preserves truth and has a length bound polynomial in input length plus a, with standard exterior polynomial degree.

Then H inherits S2¹: a counterexample to a bounded induction instance at t in H yields the corresponding ambient bounded counterexample; all indices ≤t and bounded witnesses remain in H by initiality and closure. Relativized bounded quantifiers are absolute. For every old formula F, pad it above a in H by one fixed standard FP construction taking the represented parameter a. On the padded formula verifier correctness holds, and proof existence or nonexistence is absolute because its proof cap is polynomial and paid. Thus the padded verifier on F has standard exterior polynomial exponent and one represented nonstandard size coefficient/advice parameter of length O(a). Explicitly (a+n+1)^c ≤ (a+1)^c(n+1)^c. This coefficient is permitted in a formulation existentially quantifying a machine program containing such a parameter only if the ordinary program syntax and clock admit the corresponding parameter compilation. For the **fixed standard verifier with parameter**, this conclusion needs no such program-syntax step.

This is a sufficient conditional bridge; the cutoff hypothesis is not a result of CRT. Also we do not infer correctness of the exhaustive tautology machine in arbitrary weak models solely from correctness in the standard model; it requires actual bounded semantic transport in the ambient. J merely being a length cut closed under standard multiplicative constants does not suffice: e.g. in an ultrapower the additive cut {b:b≤C H for some standard C} contains H but not H² for a nonstandard H. This is a purely cut-theoretic example, **not** an assertion about the exact J of CRT's models. The auxiliary elementary sequence control gives the same phenomenon with f(i)=i+1 and paid sequences bounded by C(i+1). Its square is not paid.

## 3. Finite-window resource and strong-security obstruction

A conceivable strategy is to use finite KPT/Herbrand student games to force correctness in a paid window [a,a^D] for every standard D, compactness afterward. That would need a uniform model and a common verifier, not a growing verifier family. Even if one has a correct finite exchange that keeps all requests in that window, the usual honest prover time 2^{O(n^c)} at request length n can cost 2^{O(a^{Dc})}, whereas the final forgery length might be as small as a. If the window is only linear [a,Ca], this specific cost growth is bounded by 2^{O(C^c n_final^c)}; polynomial windows change the exponent from c to Dc. These inequalities are formalized; this is **not** a criticism of the paper's theorem, whose particular KPT proof and resource schedule must be analyzed on its own terms.

Requiring one fixed V to be secure against *every* exponent of 2^{poly(n)} is incompatible with cofinally many false accepts, hence with external NP≠coNP when V is a complete polynomial-cap TAUT verifier. Proof:
* If the set of lengths admitting a false accept were finite, hardcode the exceptional finite set and decide them correctly. Completeness plus eventual soundness would give a standard NP algorithm for TAUT.
* Otherwise enumerate all n-bit candidate formulas and all proofs up to the fixed polynomial cap p(n), and test the polynomial verifier and exhaustive TAUT decision algorithm. Uniform deterministic time is at most 2^{O(n+p(n))} times the cost of those tests, hence 2^{poly(n)} with a fixed exponent. On infinitely many lengths this outputs a false accepted pair, contradicting any security assertion ruling out this exhaustive uniform adversary.

Therefore enlarging the security assumption to all polynomial-exponential budgets is not a credible way to pay all windows for a single fixed verifier under NP≠coNP. This does **not** exclude choosing carefully parameterized verifier families or proving a separate model cutoff theorem.

## 4. Two further soundness barriers: padding and conversion to literal EF

A tempting repair for the previous scheduling problem is to pad any short final false acceptance to the biggest earlier query length, to make its security budget larger. But an efficient, length-unbounded, truth-preserving padding routine that transports **all** accepted proofs, including false proofs, is incompatible with ordinary uniform computational soundness at sufficiently large target lengths.

Indeed, if (F₀,π₀) is a fixed false accepting pair, hardcode it. For every large allowed target length n, pad F₀ to length n and efficiently lift π₀ to a proof accepted at the padded false instance. This is a fixed uniform adversary with success 1. It requires length-cofinal or exact padding on an efficiently enumerable recognizable set of target lengths, and polynomial time in target length; it cannot be inferred from neutral formula padding alone. Thus any genuinely computationally sound but not information-theoretically sound argument must fail this *all-accepted-transcript* transport property. Honest-only padding may still work but cannot repair a forged final transcript.

Secondly, suppose an FP total conversion sends every accepted argument transcript V(F,w) to a valid native literal EF proof of F. Standard EF soundness then implies information-theoretic soundness of V. With V complete and polynomial witness bound, already NP=coNP in ordinary standard arithmetic. Consequently under NP≠coNP no such total conversion exists. Merely having a computationally sound argument for a problem containing TAUT does not supply the actual short EF proof certificates needed for original 5.14/5.15. Honest-only conversion is different: it requires a source subclass of real honest computations and actual short EF certificates therein. That is the proof-sensitive gap at the NoPair route, not bridged by this cryptographic theorem.

## 5. Lean results and scope

`WindowBridge2731.lean` checks 14 elementary arithmetic/logical facts: polynomial core downward, anchor membership, addition/multiplication closure, linear/poly-window exponent budget, padding cost, linear sequence family addition/seed and missing square, all-transcript EF sound conversion, complete-sound consequence, neutral padding correctness transfer, and false-padding soundness obstruction. These are Mathlib/Lean arithmetic and logical kernels, not a formalization of CRT's randomized KPT theorem, external nonstandard cuts, actual native EF proof checker conversion, or the S2¹ model theorem. The latter conditions and proofs are explicitly mathematical and conditional here. No new credible unconditional/presumed-true premise yielding original Oliveira 5.14/5.15; prior Pure/Mixed/NoPair results retain their stated scope. No BRCP route revisited.

Next useful direction: direct proof-sensitive source restricting honest argument transcript conversion (inspect fixed verifier inference DAGs) rather than enlarging security exponents or imposing impossible forged-proof padding. A genuine common poly-paying model cutoff under CRT's precise named premise would also be a substantial advance, but is not supplied by the cited theorem.
