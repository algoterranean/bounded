# E693 — Authentic induction finders in typed live cones, and the two-row SAT-bit obstruction

This cycle relates E685's ordinary binary early-search typed proof criterion to actual induction source terms. Positive results: genuine open notation-induction finders have an exact compact index/bulk prefix factorization; genuine length-clock numeric open induction finders are compact FP observers; fixed locally bounded higher truth/finder computations admit a controlled extension of the typed resource calculus. Negative result: a real Σ₁ᵇ induction transition root, already with endpoint 2, can force an output of a single bit equal to arbitrary bulk SAT. Thus output-width bounds alone cannot type actual higher induction witnesses, and there is a concrete complexity obstruction to generic normalization. No unrestricted ordinary higher nonproof or original fixed L₂ nonproof.

## 1. Actual open PIND finder has a provable prefix factorization

Use the genuine PV source from Cycle690/Z689: for every fixed actual open formula A(y,a), with its actual Boolean χ_A, form J_A(a,y) by notation recursion along the ancestor chain of y. Base J_A(a,0)=0. For nonzero child t with parent u=msp(t,1), return t if A(u)∧¬A(t), otherwise retain J_A(a,u). The variant which also resets to zero when A(t) holds has the same argument below. Bound t discharges the literal guarded Def2.2 recursions. Actual source root T_A says that under A(0)∧¬A(y), the returned nonzero transition z has A(msp(z,1)) and ¬A(z). That root is an actual paper-proved universal theorem, not an unconditional defining equation.

A stronger open invariant is also provable in bare PV with exactly these actual functions:

    |J_A(a,y)|≤|y|,
    J_A(a,y)=msp(y, |y| ⊖ |J_A(a,y)|).             (Prefix)

Here ⊖ is the reviewed genuine truncated subtraction, msp and length source operations. Proof by open PIND on the conjunction, not by treating standard numeral chains as all internal elements. At y=0 both sides zero. At nonzero y, u=msp(y,1) has |u|=|y|−1. If the defining update returns y, the claimed shift index is zero. If it returns zero, msp(y,|y|)=0. If it retains J_A(a,u)=v, induction gives |v|≤|u| and v=msp(u,|u|⊖|v|). The actual source iterated shift identity msp(msp(y,1),r)=msp(y,r+1) with r=|u|⊖|v|, plus the elementary nonnegative subtraction equality r+1=|y|⊖|v|, gives the exact claim for y. These are universal actual PV arithmetic identities already used in the reviewed E605/E613/L612 developments. Def2.2 proposals satisfy the actual bound: retain v≤u≤y from the literal recurrence bound, or choose y/0, so no unsupported unguarded step is assumed. This proves (Prefix), a universal open theorem of the same actual bare source.

Define genuine prior-term composition K_A(a,y)=|J_A(a,y)|. Then K_A≤|y|, and its bit length ≤bitlength(|y|) (allow harmless +1 for zero convention). This is an **ordinary FP compact observer** even when all y,a are bulk: actual output bound proved, actual J_A evaluation polynomial in the full supplied argument lengths since A is fixed open in PV and the notation chain has |y| steps. May name a clipped copy with explicit budget 2+bitlength(|y|), equal by the proved bound. Reconstruct exact J_A as the ordinary FP bulk function Prefix(y,K_A) using (Prefix). These are provable substitutions, not semantic arbitrary replacement of one algorithm by another.

Hence an actual PIND-derived witness whose subsequent live uses are its position K_A or other explicitly short FP observations of its bulk prefix can be admitted directly into E685's typed DAG. If y is compact then J_A itself is compact by its bit-length bound; if y is bulk, retain J_A as bulk, with K_A compact. The authentic root may inspect both in logical predicates, which is unrestricted by the live witness cone discipline. Arbitrary PH computation on the full bulk J_A remains prohibited.

This does not magically make all J_A values short: take open A(z,a): z≠a and endpoint y=a>0. Every proper ancestor of a differs from it, so the terminal child transition is a; actual J_A(a,a)=a. Its value can carry the entire bulk endpoint. Compact **position**, not compact prefix contents, is the resource gain.

## 2. Actual length-clock numeric induction finder gives a compact observer

For fixed actual open A(j,a), numerical endpoint n and supplied length-clock w, form ordinary FP finder F_A(a,n,w) by actual notation recursion on w, bound |w|:

    F_A(a,n,0)=0.
    At nonzero child y with parent u, let j=|u|.
    If j<n ∧ A(j,a) ∧ ¬A(j+1,a), return j+1;
    otherwise retain earlier r=F_A(a,n,u).

This is genuine Cobham formation: prior term g=0, bound B(a,n,w)=|w|, h0/h1 use |u|, actual Boolean χ_A and the same guarded conditional for each branch. At nonzero y, child length =|u|+1, so proposed j+1=|y|; retained r≤|u|≤|y|. Base fits. Thus exact Def2.2 defining guards discharge. Index+1 avoids ambiguity with a transition at j=0.

Let k=min(n,|w|). Actual open PIND proves the invariant

    A(0,a) ∧ ¬A(k,a)
       → 0<F_A(a,n,w)≤k
         ∧ A(F_A(a,n,w)⊖1,a) ∧ ¬A(F_A(a,n,w),a).

Base: k=0, antecedent false. At child if k unchanged, update condition j<n false and previous root applies. If k increases by one, previous k=j. If A(j) true and A(k) false, return new k=j+1, satisfying the invariant. If A(j) false, apply previous invariant and retain that transition, still ≤k. Thus genuine open PIND root, no unverified shortest-search totality. For supplied n≤|w| obtain

    A(0)∧¬A(n) → ∃j<n (A(j)∧¬A(j+1))

with the actual term j=F_A⊖1 and F_A>0. Conversely the term-root plus universal step A(j)→A(j+1) for j<n gives A(n) by ordinary logic. This is an actual universal finder presentation of numeric induction for this fixed open formula at the supplied length clock, not unrestricted full-value induction or arbitrary bounded quantifier induction.

Because F_A≤|w| on *all* arguments (also if n enormous, the loop searches only min(n,|w|)), its output bit length ≤bitlength(|w|) and evaluation ordinary FP of full supplied values. Thus F_A itself is an admissible compact observer in E685 even with bulk a,n,w. Actual compact result j may subsequently be used in compact PH terms; its theoremhood is from the real source proof above, not a freely added semantic observer. This explicitly supports length-clock numeric induction roots within the typed proof class (coordinate L692 for the wider source enumeration).

## 3. Local bounded higher predicates: extension of the typed evaluator

A genuine higher-level induction finder may not be ordinary FP in all its supplied arguments. A useful extension of E685's criterion is nevertheless possible if the **actual induction predicate** is local on bulky trace data.

Fix a bounded formula φ(z,u,B) (or its literal open-equivalent Boolean check in the actual U_i vocabulary; B denotes one or more bulk values). Assign numerical terms C/B types as E685. Require that each atomic evaluation of φ uses only ordinary FP bulk operations, FP short observers, and PH functions/predicates on compact operands. Additionally every bounded quantifier ranges over values whose *numeric bit lengths* are compact: e.g. its bound is a C term, or is |B|^q formed as a numerical length-based C bound for fixed q. At each quantifier add its bound variable to compact context. If a bound depends on earlier quantified compact variables, evaluate it by the same discipline. Fixed syntactic depth. This does not ban arbitrary bulk arrays, but does ban unrestricted PH decisions on a bulk argument or an unbounded search over all bulk-sized assignments. A Boolean atomic predicate on bulk data that is ordinary FP is an allowed observer with output one bit.

Then under E685's canonical estimates (compact bit lengths poly(ℓ), bulk bit lengths exp(poly(ℓ))), actual truth of φ is deterministically computable in exp(poly(ℓ)). Proof: typed atomic computations have that bound. A C bound has numeric value ≤2^{poly(ℓ)}, so even complete deterministic enumeration of its quantified range costs exp(poly(ℓ)). Fixed number of nested bounded quantifiers multiplies these costs, still exp(poly(ℓ)); all visited numeric indices have compact bit lengths. Boolean connectives preserve the bound. Prior compact input lengths and actual supplied bulk lengths can be used as explicit budgets. This handles bounded number quantifiers well beyond ordinary FP observer loops when indices themselves compact: output is only a bit, evaluation cost exp(poly(ℓ)), precisely what native replay permits. No PH calls on arbitrary bulk strings are concealed in this enumeration.

Thus a **local-truth gate** can be added to E685's sufficient replay class: it is a genuine named function in the chosen higher vocabulary with certified standard meaning as truth of this fixed local formula, and evaluated by the preceding actual algorithm (not necessarily ordinary FP in full data lengths). Its output is C and charged exp(poly(ℓ)). This is an extension of the resource-typed theorem, not a new conservative universal axiomatization of T₂^i. The source theorem/definition identifying a symbol with this truth function must be supplied from actual higher proof, not inferred just because a useful algorithm exists.

Two consequences for an already legitimately defined higher-level induction-finder symbol:

- For a numeric endpoint c of compact bit length, a prescribed least transition finder or specified bisection transition finder for such φ can be evaluated by deterministic enumeration/bisection. There are at most c≤2^{poly(ℓ)} indices in enumeration, each actual φ evaluation exp(poly(ℓ)), hence total exp(poly(ℓ)); output j<c has compact width. As long as this is the symbol's exact specified standard function, candidate queries may use it as another compact gate. Do not replace a least finder by any other witness in an existing proof: proof terms can distinguish them.
- For bulk endpoint c, a prescribed **bisection** finder (maintain φ(l)=true, ¬φ(r), evaluate midpoint, update half with opposite endpoints, stop adjacent) uses O(|c|) evaluations and actual integer arithmetic, so if φ has the preceding locality with current index treated bulk, cost exp(poly(ℓ)). Result j may have bulk bit length and must stay bulk; can later take compact observations. A truly least-transition finder searching up to the numeric c may require 2^{exp(poly(ℓ))} iterations instead. No general equality of its value to bisection and no complexity transfer for that case. For notation PIND on a bulk endpoint, the ancestor chain has length |c| and prefix-position representation of §1 provides a compact index even though transition value itself is bulk.

Buss §4.3 describes the universal higher presentation through induction failure points named by appropriate higher functions (source E637); our resource analysis only needs the actual symbol's definition/standard semantics and genuine source root. It does not assume that all source presentations choose bisection, or that merely producing some transition finder makes its root an authenticated theorem. The explicit PV open finders of §§1–2, by contrast, have given direct genuine open PIND proofs and exact reconstruction.

With these local-truth and correctly identified finder gates, E685's live-cone Herbrand contradiction theorem still holds: compact outputs remain poly(ℓ), bulk outputs exp(poly(ℓ)), each newly admitted gate has deterministic exp(poly(ℓ)) runtime, and finite topologically ordered native dialogue/replay keeps all genuine early traces within ordinary binary d=2^ℓ. No fixed polynomial-time upper bound in full input is required of these additionally local gates, only the precise compact/bulk parameter-sensitive bound proved above. This is a concrete broader proof class tied to bounded predicates and actual source finder meaning.

## 4. Genuine higher induction with a one-bit transition can nevertheless encode arbitrary bulk SAT

Output width by itself is not enough. There is even a genuine tiny authentic higher induction instance requiring the difficult computation.

Let SAT(B) be the ordinary bounded existential Σ₁ᵇ predicate for satisfiability of the standard binary CNF encoded by numerical word B, default false if malformed. Use the conservatively named FP^NP characteristic function s(B) in the actual T₂¹ universal extension (Buss Thm18/§4.3, already audited E637). Its exact standard semantics is 1 iff SAT(B); the usual higher definitional extension can identify the predicate with its characteristic function. Define the fixed Σ₁ᵇ formula

    A(j,B) := (j=0) ∨ (j=1 ∧ SAT(B)).

At endpoint 2, A(0,B) true and A(2,B) false in every case. Any genuine numeric induction transition finder f_A(B,2) satisfying the actual adjacent-transition obligations

    j<2 ∧ A(j,B) ∧ ¬A(j+1,B)

is forced to have exactly

    j=s(B).

Proof: if SAT(B) false, A(0) true and A(1) false, whereas A(1) fails, so unique transition j=0. If true, A(0),A(1) true and A(2) false, so unique j=1. The resulting universal root has a straightforward actual proof in the conservative higher language: use the genuine s function and its defining equivalence, distinguish s=0 and s=1. No unproved least-vs-bisection issue since there is only one transition. This is an actual instance of the induction failure pattern, with endpoint fixed 2, not an arbitrary ad hoc query language. Its one-bit result, chosen by the authentic transition clauses, computes bulk SAT.

Consequently treating every short-output authentic higher induction witness as an ordinary-FP clipped observer would yield an ordinary polynomial SAT solver even at this fixed endpoint, contradicting P≠NP if assumed. The obstruction is not finding a short index among many; it is actual truth of the induction predicate on the bulk argument. Clipping the answer to one bit cannot change it. The local truth gate §3 correctly does **not** admit this formula on arbitrary bulk B: its SAT witness bound has bit length polynomial in |B|, possibly exponentially large in compact parameter ℓ, so the relevant bounded variables are not all compact. An oracle on B is a bulk PH call, prohibited in the typed calculus.

A slightly weaker normalization would implement this actual one-bit finder through a fixed E685 typed DAG given arbitrary B as sole bulk input (and compact constant 2). Since every compact quantity has length poly(log(|B|+2)), each compact PH computation has ordinary deterministic quasipolynomial time in |B|, while ordinary bulk operations are polynomial. This yields SAT in quasipolynomial time, not known to contradict P≠NP and indeed the sort of extra sufficient hypothesis E661 uses. Allowing §3 local truth gates still gives this quantitative bound: with compact bit sizes poly(log|B|), enumeration of all such indices is quasipolynomial in |B|. Thus no generic typed realization of this genuine source finder is a routine theorem of syntactic output size.

Using E677's exact genuine ordinary-clock delay trace padding makes the same point at the actual native trace interface. For any fixed L∈NEXP and input x of length m, use d_x=2^m+val(x) ordinary binary exponent, fixed positive raw F₀ and actual delay table with width w=poly(m) and elapsed τ=4·2^w+w. The full genuine reply has exponential size in m and fits ordinary clock. Ordinary FP bulk processing on its actual tally can build the Cook–Levin B encoding the bounded nondeterministic L computation on x (as in E677; choose w large enough). Apply the above authentic induction finder j=s(B). If all such actual source roots admitted a uniform per-symbol typed realization through bulk FP gates, compact PH operations and local truth/observers, its output j would be computable in EXP in m: bulk computation size/time exponential, compact lengths polynomial m, deterministic compact oracle/enum costs exponential. Actual delay record itself constructible in EXP. This would yield NEXP=EXP. This is a conditional obstruction under the explicit separate hypothesis NEXP≠EXP, not assumed or inferred from P≠NP, and not a counterexample to proof-selected normalization on canonical traces. It sharpens E677's generic term barrier by tying the one-bit output directly to an authentic induction transition root.

## 5. Exact scope and next step

E685's restricted typed proof calculus can incorporate authentic open notation PIND roots through actual bulk-prefix/compact-index factorization and length-clock numeric open IND roots through the genuine compact finder observer. It can further admit proof-local fixed higher truth/finder gates with verified compact quantified-value bounds, as §3; their resource cost is explicit and compatible with the live-cone native diagonal. This is not merely an arbitrary choice of a small set of truth predicates: §§1–2 provide actual genuine source theorem proofs and exact functional substitution, and §4 exhibits an actual higher induction formula witnessing the boundary.

What remains is a proof-specific theorem ensuring that an arbitrary putative ordinary higher proof can be normalized so that its **live** induction uses are among these/local forms (perhaps with authenticated root-preserving substitutions), or a new bound even for the bulk-SAT-type source uses. The genuine higher universal calculus certainly contains induction predicates outside this restriction; the tiny endpoint-2 example explains why a blanket "short finder → compact observer" rule cannot work. This does not show that every proof of our target necessarily uses that bad root, nor that none has a restricted proof. Since the restricted class is refuted by the previous diagonal, any hypothetical proof must rely on untyped live dependencies or fail the proposed normalization. No unconditional ordinary higher theorem, fixed L₂ nonproof, new clock family or arbitrary source-theory equivalence is claimed.
