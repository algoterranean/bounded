# ROOT2943 — exponential-OWF deterministic challenge selection for internal circuit degree

A conditional *refutation* theorem for the actual internally quantified standard NP⊆P/poly assertion C_int (D2930), not conventional global deterministic D and not independence under this same premise. It complements the positive-model growth-window criteria and identifies why strong crypto makes that model route implausible. No BRCP, PaidEscape, or certificate size padding as an added hypothesis.

Let f be one ordinary total length-indexed FP one-way function, assumed nonuniformly secure against circuits of size 2^{εm} for some fixed ε>0 on all sufficiently large security lengths m (usual negligible success on uniform input m-bit x, stronger than we use). We only need the weaker consequence: no such circuit family at arbitrarily large m correctly inverts EVERY image of f_m. This is an exponential-time nonuniform security assumption, not ordinary polynomial OWF existence. It may be a familiar strengthened cryptographic hypothesis, but it is still unproved and is explicitly stronger than ordinary OWF.

Use the exact ordinary C_int of D2930:
    exists positive unary u for all unary stages n
    exists actual Boolean circuit C with
      PowLE(physicalCodeLength(C),n,u)
      ∧ forall actual legal F,w of physical lengths≤n
                (Val(F,w) → Val(F,C(F))).
Here one common internal degree d=|u|, C can vary by stage, clipped PowLE is actual FP in the explicit physical code length and unary carriers. Standard truth iff NP⊆P/poly, not stage-local W_all, which is standard true.

**Theorem:** Under exponential nonuniform OWF assumption above, U (true universal-open ordinary LPV) proves ¬C_int, **without** promise-BPP=promise-P or other derandomization. Hence U_b and compatible true-universal extensions also refute it. In particular under this premise C_int cannot be independent of U. Bare PV still requires proving the concrete witness identity; true standard identity alone is not bare PV proof. This says nothing by itself about proof of conventional ¬D in U. To derive a C_int circuit from a single internally clocked D in arbitrary U models would need a represented physical bound for circuit construction, not furnished by internal degree/time cap. This precise separation matters.

## 1. Uniform adversarial challenge with security length logarithmic in explicit candidate code

For legal circuit C of physical encoding length L and degree d, choose fixed exterior stage 
    N=(d+B)^k,
where k,B constants chosen below. In this stage ask actual search circuit C (if legal and cap L≤(N+2)^d). It has an ordinary stage evaluator with fixed padding/length guard and actual decoded assignment. For security length m build actual standard Cook/Tseitin raw CNF F_y for f_m(x)=y; its length, actual genuine satisfying assignment construction from seed x, and reverse projection of any actual verifying witness to an f-preimage are bounded by fixed polynomials in m. Ordinary unary variable naming overhead is polynomial; no succinct formula/bare predicate assumed. 
Define
    s = L+N+B+2,
    m = A·bitlength(s)
for one fixed integer A. Thus 2^m ≤ (2s)^A, and m≥A log₂(s). Choose A large so standard circuit size of inverter
    y -> build F_y -> padded C(F_y) -> verify actual Val and project
is at most 2^{εm} whenever L,N,m satisfy this choice. The circuit compiler overhead is fixed polynomial in L+N+m (including actual physical evaluator, fixed f circuit and projection) and all constants absorbed in A and B; N included in s, not silently free stage padding. Since m≤A(log₂ s+1), m=O(s), so one fixed polynomial size s^b dominates inverter size; take εA>b plus harmless slack. All these are ordinary deterministic Boolean circuits with fixed C and N, not oracle circuits.

For the stage restriction, cap L≤(N+2)^d implies
    log₂(s) = O(d log₂(N+2)+log₂(N+B+2)) = O_k(d log(d+B)).
Hence m≤O_{A,k}(d log(d+B)), and actual F_y/w physical lengths are ≤p(m) for one fixed polynomial p. Choose k bigger than deg(p)+2 and B sufficiently large after fixing k and A; polynomial (d+B)^k dominates p(O_{A,k}(d log(d+B))) for every d≥1 (including finite small values), and m large enough for security threshold. This is why security parameter can depend on actual C size while chosen stage itself depends only polynomially on unary d.

If C correctly returned a validating witness on every F_{f(x)} at that m, the above hardwired inverter would invert EVERY image of f_m within 2^{εm} circuit size. Strong crypto rules this out for any legal C and d; there is at least one x with actual failure Val(F_{f(x)},C(F_{f(x)}))=false. Importantly the answer on y need not equal original seed x; any genuine preimage suffices for contradiction.

Now exhaustively scan all 2^m ordinary m-bit x, build raw F_{f(x)}, genuine actual Val witness w_x from x, evaluate C, check actual decoded Val. Return first (F_{f(x)},w_x) on candidate failure (fixed dummy for invalid inputs/if no failure). This search takes time polynomial in s by 2^m≤(2s)^A; s is polynomial in actual inputs C and unary d. Hence it is an actual FP term Bad(C,u). No simulation of unbounded native solver, no need for approximate counting or pseudorandom sampling.

The standard true universal-open identity is, for all actual C,u with valid d and stage N=(d+B)^k and clipped cap,
    Bad(C,u)=(F,w) -> legal and |F|,|w|≤N
                   and Val(F,w) and ¬Val(F,C(F)).
Use actual native raw CNF verifier and ordinary circuit evaluation (A2806/D2930 historical), projections and guards, not a stipulated witness extractor: deterministic actual Cook transform of f's fixed FP evaluation yields both directions and actual witness. All operations open LPV, so the true universal identity belongs to U. In any U model with C_int's witness u choose represented stage N(u), obtain actual C with universal search correctness, apply Bad, contradiction. No external degree substitution needed, no materializing n^d; actual explicit C is the paid input to the bad-instance finder rather than a separate artificial assumption.

Four Lean kernels check exact logarithmic exhaustive cost, size domination, finite selection, and verified positive failure. Actual native cook/padding/Val interface reused (D2930/G2932), asymptotic strong OWF and arbitrary circuit compile are external, not new serialized Hilbert proof.

## 2. Compare other security regimes and prior art

Z2939 analyzes weaker subexponential nonuniform OWF security (size 2^{m^δ}, δ>0) with fixed security m=(d+B)^a and polynomial stage N large enough. It gives genuine bounded negative theorem U_b⊢¬C_int from corresponding a.e. exponential-power SAT-search circuit hardness, since ∀u,C guarded clipped size ⇒ ∃F,w≤N positive error is a true universal closure of bounded matrix. To get U proof in that more general subexponential regime, external promise-BPP=promise-P permits deterministic approximate-count bad-seed selection via greedy prefix; in APX^all the actual probability symbol supplies that term without derandomization, since bad mass≥1/2 and every valid oracle can select a bad seed. Here the stronger EXPONENTIAL security exponent lets log-of-explicit-circuit exhaustive probing be ordinary FP without any derandomizer. Ordinary polynomial OWF alone has no such consequence and cannot rule out the internal varying exponent based on these bounds. 
The method adapts the known antichecker/constructive hard-instance ideas (Pich–Santhanam, [Self-Provability of Circuit Lower Bounds, ECCC TR23-199](https://eccc.weizmann.ac.il/report/2023/199/download/), fixed external exponent; Z2915) to the single internally quantified unary degree and actual explicit code size. Not a priority claim for cryptographic hard-instance generation itself. Native circuit size bound as explicit resource is essential. 
D2938 and Z2939 separately establish uniform subexponential-secure OWF exclusion of ANY full D-positive FP-closed initial cut, even with arbitrary variable nonstandard code. This is a model-shape barrier, not U_b proof of ¬D, since arbitrary U_b models are not full initial cuts with represented uniform actual traces. For C_int the actual CIRCUIT is explicit in the quantifier and can be scanned by polynomial-time functions in its size; for D the clock value may be represented in binary but its entire allowed execution-history grid or circuit size need not have a represented string. No inference of positive/negative global D proofs from this result. 
