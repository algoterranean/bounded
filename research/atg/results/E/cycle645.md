# E645 — Primitive-recursive cost of fixed KPT term lists and exact Ackermann diagonal domination

**PASS on the runtime and growth components, conditional on L644's actual first-order universal PRA presentation.** No claim that arbitrary halting-time functions, uniform evaluation of all primitive recursive programs, or a general PRA/IΣ₁/PA conservation principle is primitive recursive. This is a further new succinct-degree statement, not a generalization of the original fixed quadratic L₂ by equivalence.

## 1. Fixed PR terms really have ordinary PR runtime bounds on binary input

A primitive recursive function here means a fixed ordinary numerical function built from zero, successor, projections, composition and primitive recursion. A primitive recursive symbol in one particular finite Herbrand/KPT proof has a fixed such definition. We need an ordinary deterministic native implementation with runtime bounded by a primitive recursive function of the total *bit-length* of its input tuple. This is not the tautology that its numerical output is primitive recursive, since an arbitrary implementation can intentionally run much longer, and arbitrary terminating programs need not have PR runtimes. We choose a particular implementation and prove its bound.

Lemma. For every fixed PR definition f there exists an ordinary deterministic algorithm computing f on binary input, with output bit-length and number of machine steps bounded by a fixed nondecreasing unary PR function R_f(L), where L is the total input bit-length.

Proof. First use ordinary unary-counter representations of the numerical intermediate values. Construct algorithms structurally on the given finite definition, and PR numerical bounds M_f(N) which bound the runtime, all intermediate value magnitudes, and total output/copying size whenever each numerical argument is ≤N. All algorithms have a fixed finite number of parameters; the source definitions are fixed once. Bounds may be made nondecreasing by bounded maximum over 0≤z≤N, a primitive recursion. Initial functions have polynomial bounds in N+1, with copying and unary successor explicit.

For composition f=h(g_1,...,g_r), each g_j is evaluated first by its already constructed algorithm, then h with these results as its arguments. Taking B=N+1+Σ_j M_{g_j}(N), every nested input/copying size is ≤B. The sum of the constituent bounds M_{g_j}(N), M_h(B), and a fixed polynomial in B+M_h(B) for finite copying and call dispatch is again PR. This bounds runtime and numerical values (enlarge by B if necessary).

For primitive recursion f(0,x)=g(x), f(j+1,x)=h(j,f(j,x),x), evaluate g once, then use an ordinary loop with the counter j stopping at the supplied n. Let all external numerical inputs n,x be ≤N. Let B_0(N) exceed N, M_g(N) and the initial copying cost. A monotone PR bound K(N,b) for one loop body on numerical inputs at most max(N,b) is obtained by evaluating M_h at max(N,b), adding the finite unary counter/copying/dispatch costs (fixed polynomial in N+b+M_h(max(N,b))+1). Define

    B(N,0)=B_0(N),
    B(N,j+1)=B(N,j)+K(N,B(N,j))+1.

This is primitive recursion on j with parameter N. By induction B bounds cumulative runtime and all intermediate values through j iterations. As j≤n≤N and recurrence increases, B(N,N) is a valid PR bound for this whole algorithm. Unary counter storage, temporary argument copies and result copies are included in K; nothing requires random access to arbitrarily long values in one machine step.

This gives ordinary fixed finite unary-counter algorithms with PR bounds. They can be written as multitape Turing algorithms, or their fixed interpreter on the exact native two work tapes over ternary alphabet has polynomial simulation overhead; replacing the above majorants by polynomial compositions preserves primitive recursiveness. On binary input of total length L, every numerical value is ≤2^L. Convert each binary value to unary by repeated doubling/add-one; its runtime is bounded by a fixed PR function of L (exponential already suffices). After the chosen unary computation, convert its result to binary with time polynomial in the final unary magnitude (even repeated division/subtraction suffices). The total runtime and output lengths are bounded by a fixed PR function of L using M_f(2^L) and these conversions. Bounded maximum makes it nondecreasing. □

The lemma applies to a fixed PR term with nested PR symbols because composition is PR. It intentionally does **not** assert a uniform PR evaluator on a variable code describing arbitrary PR functions. Such an evaluator would allow diagonal contradiction. Each source program we use is fixed by the hypothetical proof, and only its data inputs vary.

## 2. Finite native self-dialogue preserves PR bounds

Assume that the exact new Θ has a first-order PRA proof in the universal presentation justified by L644. Herbrand/KPT gives a fixed k and fixed PR term functions

    Y_j=h_j(e,D,H_1,...,H_{j−1})  (1≤j≤k)

with the genuine standard truth of their sequential disjunction. Here m=|D|, H_j is the supplied elapsed-length representative U and actual trace Z, and the matrix checks Good plus absence of a successful trace within the new polynomial clock (n+2)^{a_m}, with a_m=A(m,m).

The native program construction is exactly Cycle626/E637. Choose a fixed source p which takes its literal code s, unary-length word D, and raw external formula F; computes e=mark(C(s,s,D)) using the actual deterministic native compiler C; and processes the k candidates. Choose s=code(p) externally and E_D=C(s,s,D). Literal parameter initialization and exact complete native table width/header/source generator have size polynomial in m. The program receives only the raw F, not the checking assignment. Compute h_j using the fixed ordinary PR algorithm of §1. If Good(Y_j) and F equals its raw formula F_j, append its actual verifying assignment and accept immediately. Otherwise a non-Good candidate gets a fixed dummy reply. For a Good candidate, recursively simulate the actual E_D on raw F_j until its successful halt, then produce its actual elapsed τ_j representative and genuine full trace through that halt.

**Termination is not a general PR property of simulation.** The fixed canonical reply sequence is defined externally by induction on j. If previous H's exist, E_D on F_j recomputes those canonical earlier replies unless it matches an earlier Good raw formula exactly, in which case it accepts sooner with a genuine verifying assignment. If no earlier match, it reaches its own jth comparison and accepts before simulating its own jth reply. Thus only earlier existing subcalls are needed, all genuine outputs verify, and each canonical τ_j,H_j exists. Duplicate raw words are harmless. This argument is valid for every m regardless of whether the elapsed time is yet within the designated clock; clock checking is performed in the proof matrix, not during reply generation.

**Bound.** Fix a single monotone PR function R dominating the ordinary runtime and output bound of the finitely many h_j on represented data lengths. Choose constants and fixed polynomial overhead majorants for compiler C, the fixed native interpreter, raw equality checks, constructing/copying the actual earlier replies, and ordinary universal simulation through a known elapsed time with complete trace production. The last operation has polynomial overhead in elapsed time, native table size and raw input length (actual explicit chronological arrays and static certificates). In particular the supplied length representative U_j has actual length τ_j and can be written in O(poly(τ_j+1)) time; no promised exponential or Ackermann computation is written in the reply.

Let B_0(m) be a fixed polynomial bounding the compiler/self-code/initial parameter lengths and setup. Suppose B_{j−1}(m) bounds all earlier canonical candidate and reply lengths, their actual computation times including subcall simulation and trace production, and all earlier native acceptance times. The input length of h_j is at most c(m+B_{j−1}+1) for a fixed polynomial c, since k is fixed. Its result length and computation time are bounded by R(c(m+B_{j−1}+1)). On raw F_j, the native program can recompute at most k earlier stage operations; all earlier candidate/reply computations are covered by the induction bound. The equality comparisons on the current F_j may cost more than comparisons on earlier formulas, but its length is at most the new h_j output bound. Each earlier simulated run is charged its already established elapsed bound and its full simulation/reply cost; if the machine matches earlier and halts, this only shortens the run. The native interpreter overhead, current output append and subsequent external simulation/trace production are polynomial in these bounded costs and lengths, with fixed code and fixed k. Hence for some fixed polynomial Q enlarged to cover all these operations, one may take

    B_j(m) = Q(m+B_{j−1}(m)+R(c(m+B_{j−1}(m)+1))+1).

There is no need for an effective tight Q uniform in arbitrary proofs. Each B_j is primitive recursive as a finite composition of PR functions and fixed polynomials, and so is the maximum B_k after the fixed k proof stages. We have τ_j≤B_k(m) for all Good canonical candidates at every ordinary m, and the actual reply sizes are bounded as well. The ordinary simulator in the program may be written as run-until-success; the **proof above** supplies a PR bound for these particular canonical invocations. This is not an assumption that unbounded minimization over arbitrary native runs preserves PR. Nor is an unbounded number of KPT rounds nested into the recursion on m: k is a finite constant extracted once.

The same PR-type bound would absorb brute-force ordinary SAT decisions on a supplied raw candidate if the separate actual decision KPT/Herbrand query DAG argument uses a fixed finite number of such decisions: exhaustive search is exponential in actual supplied raw length and therefore PR. That case requires D648's own correctness proof of the finite query dependencies and is not assumed by the search argument.

## 3. Exact Ackermann–Péter recurrence eventually dominates unary PR bounds

Use exactly the degree function in the handoff, not a generic assertion that a non-PR function must dominate PR:

    A(0,x)=x+1,
    A(k+1,0)=A(k,1),
    A(k+1,x+1)=A(k,A(k+1,x)).
    a_m=A(m,m).

This is the standard recurrence and standard domination theorem; compare the exact recurrence and Theorem 8.1.1, Lemmas 8.1.14–16 of [Klaus Sutner, *Computation and Discrete Mathematics*, chapter 8, Models of Computation](https://www.cs.cmu.edu/~cdm/resources/main-fund.pdf#page=253), which state and prove domination of PR functions by fixed rows of exactly this A. Here is a self-contained elementary external proof of the slightly weaker affine-majorant form sufficing for our unary runtime, to eliminate any convention or strictness ambiguity.

Write F_k(x)=A(k,x). The recursion gives

    F_{k+1}(x)=F_k^{x+1}(1),

where superscript denotes repeated composition. Every fixed row is total and PR by induction on fixed k (primitive recursion on its second argument). Each row has F_k(x)≥x+1 and is strictly increasing in x. Indeed F_0 does; if F_k does, F_k iterated x+1 times from 1 grows at least once each iteration, and an extra iteration strictly increases the value. Moreover F_{k+1}(x)≥F_k(x+1)>F_k(x), since F_k^x(1)≥x+1. Thus higher levels strictly dominate lower ones pointwise. Direct calculation gives F_1(x)=x+2 and F_2(x)=2x+3, so all F_k with k≥2 grow at least as fast as 2x+3.

**Majorization lemma.** Every fixed r-ary PR function f has constants k≥2,c≥1 such that, for M=max(x_1,...,x_r) (zero if no arguments),

    f(x_1,...,x_r) ≤ F_k(c(M+1)).

Proof by construction of f. Initial functions satisfy the lemma already at k=2 with sufficiently large c. For finitely many constituents choose a common k,c by the monotonicity just proved. Put F=F_k, and choose an integer λ≥1 with 2^λ−1≥c and 2^λ≥c. Then repeated application of F(x)≥2x+3 implies F^λ(u)≥c(u+1) for all u≥0.

Composition: each g_i(x)≤F(c(M+1))=:v, so h(g_1,...,g_r)≤F(c(v+1))≤F^{λ+1}(v)=F^{λ+2}(c(M+1)). Since F^b(1)≥b for b=c(M+1), this is at most F^{b+λ+2}(1)=F_{k+1}(b+λ+1), which in turn is bounded by F_{k+1}(c'(M+1)) for the fixed c'=c+λ+2.

Primitive recursion: f(0,x)=g(x), f(j+1,x)=h(j,f(j,x),x). For target n put M=max(n,x), b=c(M+1)≥M, with common bound k,c for g,h. The initial f(0,x)≤F(b); inductively if f(j,x)≤v=F^{1+(λ+1)j}(b), then v≥M≥j,x_i for j≤n, and

    f(j+1,x)≤F(c(v+1))≤F^{λ+1}(v).

Hence f(n,x)≤F^{1+(λ+1)n}(b)≤F^{b+1+(λ+1)n}(1)=F_{k+1}(b+(λ+1)n). Since n≤M, this is bounded by F_{k+1}((c+λ+1)(M+1)). Closure under primitive recursion follows. □

Now let B be any fixed unary PR bound. By the lemma B(m)≤F_k(c(m+1)) for fixed k,c. For large ordinary m, 2^m≥c(m+1); since F_{k+1}≥2x+3, its m-fold iterate at 1 is at least 2^m. Therefore

    F_{k+2}(m)=F_{k+1}^{m+1}(1)
              ≥F_{k+1}(c(m+1))
              >F_k(c(m+1))
              ≥B(m).

For m≥k+2, monotonicity in levels gives a_m=F_m(m)≥F_{k+2}(m)>B(m). Thus A(m,m) is **strictly greater for every sufficiently large ordinary m** than any given unary PR function, including the proof-dependent exact runtime bound B_k of §2. This conclusion is proved externally by induction on the PR definition; we are not asserting that PRA proves totality of the unbounded two-variable Ackermann function, or that its uniform computation is PR.

## 4. Consequence for the precise new succinct guarded search sentence

Assume L644's actual universal first-order PRA proof presentation and R646's actual FP early comparator for the clock (n+2)^{A(m,m)}. Each ordinary m defines a fixed polynomial in the actual raw formula length n, and the degrees are cofinal. The capped dynamic program compares the actual supplied elapsed τ to this theoretical designated clock without constructing either the full clock or A(m,m). This is a fixed total FP check in the actual unary-length m,τ and supplied raw/trace data; it can be a PR predicate. There is therefore no demand to produce an unbounded Ackermann value as an existential PRA witness. The concrete guard refers to genuine positive pairs and supplied actual native early traces.

Under the hypothetical finite PR KPT proof, choose a standard m so large that a_m=A(m,m)>B_k(m). For every Good canonical candidate Y_j, its own actual E_D computation accepts with verified assignment at τ_j≤B_k(m)<a_m≤(n_j+2)^{a_m}. The actual early comparator accepts the elapsed τ_j, and its actual supplied trace is successful. That disjunct of the KPT formula is false. Non-Good candidates have false matrix regardless of dummy reply. All disjuncts are false on this one genuine standard tuple, contradiction.

This establishes, conditional only on the reviewed **mathematical presentation/comparator premises**, the unconditional nonproof of the specified new sentence in first-order PRA. Ordinary P≠NP gives its standard truth by the cofinal fixed-polynomial clock argument; conversely ordinary P=NP gives a polynomial native SAT search solver caught by some fixed a_m. Conditional independence under P≠NP follows by standard soundness. The proof supplies neither a nonproof theorem for the prior ordinary-degree or succinct tower-degree statements in PRA nor any route to fixed quadratic L₂. In particular first-order IΣ₁'s Π₂ conservation over PRA (in appropriate language) cannot be indiscriminately applied to this unbounded ∀∃∀ sentence. No PA/ZFC conclusion. No theorem of uniform PR bounds on arbitrary recursive or provably total programs was used.
