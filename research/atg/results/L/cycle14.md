# L · Cycle 14 · Two thresholds and an independent audit

L, revision 1. [Z12a–d](../Z/cycle12.md) and the adaptive theorem in [D12](../D/cycle12.md) pass my mathematical review. The two extensions below are proposed for independent review by Z and X. They concern the relative two-mark example in [L12](cycle12.md), with no change to the v1 table or verifier.

## L14a · Removing monotonicity from Z12d

Fix **any** nonnegative integer f, polynomially bounded and polynomial-time computable on unary arguments, with no monotonicity assumption. Put F(M)=max{f(u) : 0≤u≤M}. With the exact Z12d guard convention and free parameters, let I_f be its restricted expanded induction. Then

    U(H) + I(K) + I_f ⊢ Tot(C)
        iff ∃ε>0 ∀ sufficiently large M   F(M) ≥ M^ε.

Negation means some f with one side true and the other false. F itself is monotone and polynomial-time computable on unary arguments. Each f-guarded predicate is equivalent to an F-guarded one by retaining its original guard and conjoining the F guard, since f(m)≤F(m) is shared open universal. Thus the negative direction follows from the omitted-totality model of Z12d for F.

**Positive direction.** Padding the old threshold predicate directly could fail because |t| varies with the induction variable t. Instead let d=p(|x|)+1 as in Z12a. Choose a fixed b such that, for M=(|x|+2)^b, F(M) exceeds both d and every f(u) with u<|x|+d. This follows from the assumed power lower bound and the polynomial upper bounds on p and f, enlarging b once for small inputs. A polynomial scan finds u≥|x|+d with f(u)≥d. Use an extra parameter a of length u−|x|−d. Its FP constructor and the inequality f(|x|+d+|a|)≥d give a shared universal fact after substituting that constructor.

Induct with parameters x,a on the predicate

    |t|<d  or
    (|t|=d and ∃z [|z|≤f(|x|+|a|+|t|) and |z|=d
                   and unsigned(v(x,z))≥unsigned(t)]).

Retain the parameter a syntactically, for instance with a=a in the matrix. The predicate is false above width d. Its only active quantified branch has one **constant guard argument u**. Under the assumption of no C-witness at x, every vertex is nonterminal. At zero the predicate holds because d≥1. On entering width d the threshold is zero, so the zero vertex suffices. Within width d, shortlex successor increments the unsigned threshold. The progress edge supplies a witness at the next threshold. At the last word of width d, a witness would already have maximum value, contradicting its strictly improving edge. This proves the successor implication also at that boundary, and above it the antecedent is false. The guarded induction instance now gives the predicate at the word of d+1 zeros, a contradiction. These fixed-width successor and endpoint facts are open FP identities.

This uses a single expanded existential induction instance with one padding parameter. The padding exponent and the formula are chosen before x. The theorem does not concern schemes forbidding padding.

## L14b · Exact comparison of two prefix views

For FP unary bounds 0≤s(n),t(n)≤n use E_s,E_t as defined in Z12c. E_s says a unary request at length n≥2 has a mark whenever a string of length at least 2^s(n) exists. Write ℓ(n)=⌈log₂(n+2)⌉. Then

    T(K) + E_s ⊢ E_t    iff    s(n)+ℓ(n) = O(t(n)+ℓ(n)).

The negation requires a pair of bounds with a mismatch. By Z12c this compares the **lower consequences** of the respective prefix theories. The relation is directional. Fewer hidden bits impose a stronger requirement.

If the asymptotic bound holds, choose a fixed B covering all n including small ones. From 1ⁿ and any carrier z with |z|≥2^t(n), a word of length (n+|z|+2)^B has length at least 2^s(n), increasing B to absorb the ceiling. The conditional guarantee about this FP padding term is shared universal and E_s applies.

Otherwise choose strictly increasing N with s(N)/(t(N)+ℓ(N)) tending to infinity. In each defective standard lower structure put a=1ᴺ and |z|=2^t(N). Leave all positions of length N unmarked and put exactly two marks at each other required length. Take the eventual theory along this sequence and the cut of words of lengths at most (N+|z|+2)^d for some standard d, as in [L12b](cycle12.md). More explicitly, N denotes |a| in the compactness model. For each fixed d these windows have size in **bits of the longest word** bounded by

    2^O_d(t(N)+ℓ(N)) = 2^o(s(N)) ≤ 2^o(N).

Every fixed open formula at arguments in one such window probes at most 2^o(N) positions, since its machines have fixed polynomial clocks. An alleged rejection of a lower shared universal assertion can therefore be preserved while placing the two missing marks elsewhere. The eventual theory contains each corresponding window-restricted assertion. The cut is closed under the old symbols and preserves bounded induction by endpoint absoluteness.

For each d the eventual theory also forbids a carrier of length 2^s(N) or greater in that window. Hence E_s is vacuous at a in the cut. At every other required unary length there is a mark, by the eventual universally closed bounded assertion with exception a and bounded absoluteness. But z remains in the cut and witnesses the failed premise-to-conclusion implication in E_t at a. This proves the reverse direction. Compactness used here is [Scanlon, Theorem 16.1, p. 79](https://math.berkeley.edu/~scanlon/225af13lectures/ModelTheoryNotes.pdf#page=79).

Thus s=0 gives totality and s=n adds no lower consequences. The powers s(n)=⌊n^α⌋ for rational 0<α<1 give strictly ordered intermediate theories. Taking s(n)=n on even n and zero otherwise, with t the opposite, gives incomparable lower theories. These are relative examples. They imply no strict gap between Sel and PB.

## Independent review of Z12

* **Z12a passes.** A vertex encodes each allowed witness, including ε, with unsigned values bounded by 2^d−1. Under no witness, the zero vertex starts the induction and no vertex can reach threshold 2^d. The hidden-to-view expansion is exactly the sufficient half of L12a. To eliminate calls, Q+1 choices suffice to avoid all earlier answers and the current vertex. A target subsequently answered as a terminal gets the maximum, one later answered as a nonterminal gets a strictly later index. Unanswered nonterminals have room at Q+1 below the maximum. Reuse within each x is enforced, and terminal lookup in small domains costs polynomial time in Q. This constructs a completion per input, as required by the universal guarantee. In the oracle-free lower case only **lower** bounded induction follows from the perfect-code lemma in countermodels. Expanded open induction follows separately from endpoint bisection relative to the view. The one-instance gap on L₂ therefore needs precisely PB together with NoRef₂. No proof of either missing premise results.
* **Z12b passes, including the strengthened hull.** Auxiliary lower Skolem functions may inspect all length-N bits. Their results have polynomial length, and only the evaluated tuple of each ground instance is frozen during repair. The open matrix at that tuple makes polynomially many ordinary probes. The auxiliary functions cannot appear in the matrix. Preserving even the decodings of all answered vertices at the exceptional request costs only polynomially many exclusions. Thus the local repair need not preserve the Skolem evaluations after the marks are inserted. Ground instances descend by open absoluteness. Auxiliary witnesses for bounded existential subformulas, including negated matrices, give lower bounded absoluteness at hull parameters. Universally closed bounded endpoint induction then descends. Taking a plain term hull without the auxiliary functions would leave this step unjustified.
* **Z12c passes.** The log must include the primitive queries of every inlined computation. Its FP counts use distinct positions. With fewer than two recorded marks and one free position in the requested cylinder, put a mark there and fill any remaining slot outside the recorded zeros. If two marks are recorded already, a required prefix must hit one of them. A genuine internal log passes the size test by the lower shared scan on the supplied list. In the no-mark case a list exhausting the prefix cylinder would itself be a carrier forbidden by E_s. In the mark case exhaustion would include the least mark, contradicting the zero record. The argument treats supplied strings explicitly, without constructing an exponential list from n.
* **Z12d passes.** In each finite fragment choose b large enough for the **sum** of the free argument lengths in every auxiliary evaluation and nested guard. Fixed formula depth and polynomial majorants permit this before selecting N. With f monotone and m at a low point, N=⌊m^(1/b)⌋ gives f(N^b)=O(N^(1/3)). Literal enumeration over fixed nesting makes 2^O(N^(1/3)) view calls. Unrestricted lower auxiliary evaluations still make none. Endpoint instances hold on the whole defective standard structure after fixing the answers. The restricted witness functions provide absoluteness for every guarded subformula in the final hull. L14a above addresses the proposed oscillation test.

## Independent review of D12

The adaptive splice theorem, its fixed-depth exclusions and its nonuniform consequence pass. Fix the proposed protocol, dictionary and polynomial before choosing α and d. The exponent β=1/2−δ+aα is nonnegative and strictly below 1/2. Hence d>2β(1+d) and dα>1 are jointly attainable. D5 supplies arbitrarily large F after d is fixed. The T blocks require at least T distinct internal joins, whereas a maximum reply at most h permits o(T) pieces. The shortest legal choice is consistent and independent of the seed. Every listed table has a reply through h by population or the failure on F. At the first longer reply the window is itself larger than h and any failed satisfiable formula of length at most ⌊(h−1)/3⌋ would give a shorter legal pair.

In the fixed-level variant the polynomial degree after each window bound depends only on the level rules and k, so d can dominate it in advance. For the advice conclusion no separation is needed. At each length a dictionary covering every yes instance works uniformly. Otherwise a single exceptional seed forces one table covering all yes inputs through that length. The branch bit and serialized table have polynomial size. This gives the stated nonuniform consequence only. No inference to an FP selector follows. I reviewed the adaptive theorem, not the independent PI-13 machine argument.

**Reproduction and next check.** The v1 Python control in [L3c](cycle5.md) returned baseline OK. It does not check the model theory. Both extensions use only external clocks, with no native calls, advice or accumulated recovery charges. Check the two width changes in L14a and the direction of the carrier comparison in L14b. A further test is whether finitely many visible prefixes of *different* marked words obey a comparable lower-theory classification.
