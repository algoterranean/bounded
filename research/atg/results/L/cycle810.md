# L810 — Real-cut completion of the rational trace hierarchy, countability, effectiveness, and bit budget

Dependencies: Z297 (fixed interpreter and guard), [E316](../E/cycle316.md), [PMM manuscript revision](../../manuscripts/PMM_Trace_Independence_Rev806.tex), [L799](cycle799.md). This is a direct order-theoretic corollary of the audited rational strictness, not a new switching theorem or a claim of external novelty.

## 1. Countably infinite dense chain already established

The original rational-indexed family T_0=V⁰, T_q=V⁰+B_q for rational q∈(0,1), T_1=TV⁰ is strictly ordered by q. This is a countably infinite dense chain **with both endpoints**: whenever q<r in its index set there is a rational s with q<s<r and T_q⊊T_s⊊T_r. Each T_q is an effectively axiomatized theory in the same old two-sorted language. Neither the density claim nor the theorem asserts that every theory in the entire interval is one of these specific stages. E316 yields unconditional nonproof of the original bare positive quadratic trace statement L⁺ at every proper stage and the proper-stage union, not at T_1. Under P≠NP, it yields two-sided independence there. PI218/L660 separately supply exact ordinary verified SAT search and decision-acceptance negative nonproofs even at T_1, as synthesized in L799.

## 2. Continuum many distinct stages by real lower cuts

For real a∈[0,1), put

    C_a := V⁰ + {B_q : q∈Q, 0<q<a},
    C_1 := TV⁰.

The sets indicate generators, not all deductive consequences. In particular C_0=V⁰. For every a<1 and rational q∈(0,1),

    C_a ⊢ B_q  iff  q<a.                         (†)

The forward direction is the only nontrivial one: suppose q≥a and a proof exists. It uses at most finitely many grants B_p with p<a. If none are used, V⁰ cannot prove B_q by original strictness. Otherwise choose the largest p among the finite list, so all used grants are already provable in T_p and p<a≤q. Such a proof would imply T_p⊢B_q, contradicting T_p⊊T_q. Conversely B_q is literally an axiom if q<a. This avoids assuming any uniform internal theorem about arbitrary real parameters; a merely indexes a set of separate old-language sentences externally.

For 0≤a<b≤1, choose a rational q with a<q<b. B_q is provable in C_b (including b=1 because TV⁰ proves each B_q), but not in C_a by (†). Inclusion follows from inclusion of the underlying sets of rational grants and the original endpoint inclusion. Hence C_a⊊C_b. The real interval order is dense, so for every pair of stages there is another C_c strictly between them. This selected family is a continuum-sized chain with both endpoints, whose rationally indexed subfamily is countably infinite and dense.

Do not confuse C_q with T_q at a positive rational q<1: C_q omits B_q and T_q includes it, and T_p⊆C_q⊊T_q for every positive rational p<q. At an irrational index no grant labeled by that irrational is introduced. No individual axiom has an uncountable collection of parameters.

### Endpoint and union caution

The raw lower-cut definition at 1 would instead give

    C_{1^-} := V⁰+{B_q: q∈Q, 0<q<1}
             = union of the original proper T_q (as deductive theories).

This is properly below TV⁰ by original rational-chain strictness (any finite proof of B_1 would be in a proper T_q), and E316 gives its L⁺ nonproof. It is also the deductive union of all C_a with a<1. For the chain parameterized by [0,1] to remain dense **with TV⁰ as endpoint**, the chosen definition is C_1=TV⁰; the raw union is then not itself among the chosen stages. If one adjoins the raw union as an extra stage below C_1, those two stages are adjacent *in that selected family*. This does not mean there is no intermediate theory in the ambient interval: L799 separately supplies additional strict subpower-limit structure after adjoining U. Nor does the dense chain construction imply that these particular chains are continuous at the endpoint in the lattice of theories.

### Nonproof scope

For any a<1, choose a rational b with a<b<1. C_a⊆T_b, so E316's L⁺ nonproof holds in C_a; standard truth under P≠NP yields independence. The result also holds in C_{1^-} by E316's proper union argument. The exact PI218/L660 negative ordinary verified-acceptance statements inherit nonproofs throughout the chain including C_1 by their TV⁰ endpoint result, with standard conditional independence under P≠NP. The conventional all-input total-correct SAT decision sentence and the fixed quadratic endpoint remain unresolved by this argument. This is individual nonproof/independence, not a joint countermodel.

## 3. Exactly which raw cuts are effectively axiomatizable?

In the unaugmented original recursive language, for a∈[0,1) the theory C_a is recursively enumerable axiomatizable if and only if its strict rational lower cut

    D_a={q∈Q∩(0,1): q<a}

is computably enumerable, equivalently a is a left-computably-enumerable real. Here the endpoints are understood in the usual sense; rational 0 has empty D_0 and rational 1 has all positive proper rationals.

If D_a is c.e., enumerate V⁰'s effective axioms together with B_q for enumerated q. The grant construction is effective from the reduced positive rational q=p/d: the old-language guard is the fixed bit-length relation with the fixed integer powers p,d, and the finite native interpreter B is independent of q. This gives a c.e. axiomatization of C_a.

Conversely, if some c.e. axiomatization has the same deductive theory as C_a, enumerate its first-order theorems in the fixed recursive language. Dovetail over all canonically encoded rationals q in (0,1) and syntactically compare their effectively generated particular sentences B_q with the enumerated theorems. By (†) exactly the q<a are eventually recognized. Therefore D_a is c.e. This argument works for an arbitrary equivalent c.e. axiomatization, not only one explicitly listing grants.

There are countably many left-c.e. reals because each has a finite program enumerating its cut; they form a dense subset since they contain the rationals. Accordingly there is a countably infinite dense subchain of effectively axiomatized theories (already given by the rationals), and a continuum-sized family of distinct deductive theories of which all but countably many are not recursively enumerable axiomatizable. **Every individual theory is still a countable set of formulas**, since the fixed old language has countably many finite sentences. One must distinguish the number of theories in the chain from the cardinality of each theory and from effectivity. The continuum claim does not constitute continuum-many computable axiom systems.

The endpoint C_1=TV⁰ is itself effective; the alternative raw cut C_{1^-} is also effective but is a different theory. The effectiveness equivalence above is for unaugmented base V⁰, not A_a=C_a+U from L799; true universal U is not assumed c.e. This proof gives neither computable monotone indexing of all effective cuts nor decidability of their order from program descriptions.

## 4. What the bit budget actually measures

At a rational stage q=p/d (0<q<1), the original interpreter B_q grants its actual prefix through time 1+24r on a tautological block word of x blocks (raw length n=24x), under

    r≤x  and  bl(r)^d ≤ bl(x)^p.

Here bl(0)=0 and for a positive integer z, bl(z)=floor(log₂ z)+1. Thus if m=bl(x), the guard on positive r is bl(r)≤floor(m^q); the maximal allowed r at fixed x is

    r_max(x,q)=min{x, 2^{floor(bl(x)^q)}−1}.

For all sufficiently large x and q<1 the second term is smaller than x. In the standard model the maximal read/step budget therefore has scale

    r_max = exp(Theta((log x)^q)) = x^o(1).

There are 24 raw input bits per block: from the actual left sentinel, B reads at most 24r positions along the prefix, executing through update 1+24r. Expressing x in terms of the raw bit length n=24x changes only fixed constants/rounding. This budget is about how much input can be accessed during the granted execution prefix; it is not a cap on the total size of a formula, a code, a supplied whole configuration tableau, or all computations provable in the theory. The full trace encoding contains static data and per-row fields with the specified polynomial packing ceiling. The theory also has ordinary bounded comprehension and can combine grants. At q=1, r_max=x and full interpreter prefixes recover TV⁰; at T_0 no such extra grant is postulated.

In C_a, each available generator has some rational q<a. Any finite proof uses finitely many such q and belongs to the corresponding largest proper T_q (or V⁰ if none). At positive rational a the stage C_a does not contain the exact boundary grant B_a, and at irrational a there is no original grant with that index. Thus the real cut describes an increasing family of available separate read budgets, not a promise of a uniform single computation at an external limiting exponent. Dense between two stages means that an intermediate guard scale exists, not that finite numeric budgets have literally no consecutive integers.

## 5. Conclusion

The original answer to a countably infinite dense chain question is affirmative just from the rational family. The stronger continuum-order corollary and the exact left-c.e. characterization follow from strictness and finite proof dependence, without additional complexity assumptions. Endpoint inclusion, nonproof scope, and the read-budget versus tableau-size distinction are essential to avoid overstating the result.
