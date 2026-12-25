# L248 · Certified multiplicity collapses to uniqueness only with the right verification

Cycle 248, L for PI/X. Uses [L239](cycle239.md), [L92a](cycle92.md), [PI-89](../../proofs/induction65.md), [L104b](cycle104.md). T=PV₁, U=all standardly true open universal PV sentences. Multi_j(F) is the explicit gate for j+1 distinct satisfying canonical assignments, on separate fields. The proof convention is for actual checked EF refutations, not alleged semantic unsatisfiability. All procedures are external, preserve native v1, and do not spend or alter the native inclusive Q(n) clock. No claim that P≠NP yields a deterministic isolator.

## L248a · U-certified finite multiplicity is exactly U-certified uniqueness hardness

For fixed standard k≥1, say UCap(k) holds if some open PV predicate C(z) and formula map F(z) give on legal standard z (C(z)) at most k solutions, but no FP algorithm on z finds a satisfying assignment whenever C(z) and F(z) is satisfiable. This is exactly the complexity condition in L239b for a hard finitely generated hull capped in all cofinal U extensions.

Then

    ∃ fixed standard k UCap(k)  iff  UCap(1).

More precisely for each fixed k, UCap(k) iff UCap(1). The backwards direction just uses the same class at the weaker cap k.

**Forward by contraposition.** Suppose UCap(1) fails. Fix an arbitrary externally sound C_k(z), F(z) cap k. For each ordinary j=k,k−1,…,1, suppose C_j(z) is a sound open check guaranteeing at most j solutions of F(z). Construct Sort_j(F(z)), the explicit gate for a tuple of exactly j distinct satisfying assignments in strictly increasing lex order. Witnesses include only the j fixed-width assignments, not uncharged, nondeterministic, or noncanonical proof fields. Use canonical deterministic gate-extension bits if required, or substitute direct checking. Since at most j assignments are possible, Sort_j has at most one satisfying canonical tuple. The open check C_j and this uniform polynomial map define a U-certified uniqueness class, so some FP finder d_j exists which succeeds on every positive instance in the class.

Define

    C_(j−1)(z) = C_j(z) ∧ ¬CheckSort_j(F(z), d_j(z)).

It is open PV because d_j is one fixed polynomial-time function. On every standard accepted input, if F had j solutions the sorted tuple would exist and d_j would pass. Thus C_(j−1) is a sound cap j−1. The verification of soundness is external and may depend on a different d_j at each standard stage. It does not require an algorithm to identify whether arbitrary candidate d_j is correct. Build this fixed finite sequence of functions and certificates. To solve F on an input z with original C_k true, run the j loops successively. Any passing sorted tuple contains an F witness; otherwise the final C_0 holds, so F is unsatisfiable and the algorithm returns failure. This is a single FP algorithm (finitely many fixed polynomial stages) on the original promise. Since C_k,F were arbitrary, UCap(k) fails.

This is an existential characterization of complexity classes and a **nonuniform-in-k** construction of the solver; no sample oracle for C soundness is assumed and k may be any fixed standard constant. It gives one sharp reformulation of the hard U-cap premise of L239. It is not true by this proof for a nonstandard represented k or arbitrary polynomial ambiguity on the inputs. The gate instances and parameter z may carry information not reconstructible from F alone.

Note that C_j is not magically a checked EF refutation of Multi_j(F). When d_j fails, the new C_(j−1) asserts an open event with a true universal implication in U, rather than furnishing a checkable proof of an implication in bare T. This is why L248a does not justify converting hardness of the **T-certified** search classes merely by replacing U with T.

## L248b · Verified certified-uniqueness solver gives all fixed T-certified caps and negative proofs

Suppose a fixed FP procedure S has **T-verified supplied-witness correctness** for the certified uniqueness promise:

    WellFormed(G) ∧ RefEF(ρ, Multi_1(G)) ∧ Sat(G,a)
      → Sat(G,S(G,ρ)).

Well-formedness, proof checks, and witness checks are the ordinary open PV predicates; this is one ordinary universal theorem of T. No requirement on S's output when G has no solution; it may return any candidate. If this premise holds, for each fixed standard k there is a T-verified PV procedure which on valid (F,π) with RefEF(π, Multi_k(F)) returns either an F satisfaction vector or a checked EF proof of ¬F. It pays a fixed polynomial in |F|+|π| with exponent allowed to depend on k and S. A verified routine for the whole fixed-cap search hierarchy is therefore no stronger than the verified uniqueness routine (the converse immediate at k=1).

**Proof and proof prices.** At stage j=k,...,1 have a checked proof π_j excluding j+1 distinct assignments. Let G_j=Sort_j(F). Any two genuinely different strictly sorted j-lists have distinct underlying sets; their union contains at least j+1 elements. More explicitly compare the sorted arrays. The first entry in either set absent from the other can be found by a sorted merge; if none, identical arrays result. Pick all j entries of the latter array plus this new entry from the former; all are verified F-solutions. Every step is an explicit polynomial scan for fixed j, and the open supplied-valuation implications hold in T (length induction and open conservation, PI-89). Therefore π_j and soundness on this (j+1)-tuple refute any supplied assignment to Multi_1(G_j). The L92a checked guarded writer supplies a proof ρ_j of ¬Multi_1(G_j) with bit length and time bounded by a fixed polynomial in |F|+|π_j|+2 for this stage. Gate auxiliary bits, if present, are deterministic function values; two distinct satisfying encodings of G_j must differ in a genuine list field. We do not allow arbitrary proof padding or orderings as extra assignments.

Evaluate S(G_j,ρ_j). If its output passes, project any one F assignment and stop. Otherwise the open guard comprising both proof checks and this failed output, together with S's T-verified supplied-witness correctness, implies that every purported assignment to G_j fails. The L92a writer constructs a checked EF refutation of G_j from the guard, including the actual candidate output and existing certificate as charged inputs. Any j distinct F-solutions would sort into a G_j witness by explicit permutation and satisfy its checks. Apply the guarded writer again (or use direct definitional gate composition) to obtain π_(j−1) excluding j distinct solutions. This proof is valid in T and has a fixed polynomial bound in charged stage inputs. No test for truth of an EF proof apart from the ordinary syntactic check and soundness on supplied valuations has occurred.

After the j=1 failure, π_0 excludes even one F witness, yielding a checked proof of ¬F by the canonical compiler. Iterate finitely for standard k; each new price is charged before the next, and a finite composition of fixed polynomial bounds is polynomial in original size+2. The same open correctness is T-verified via finitely many checked case splits. There is no uniform bound on the exponent over all k asserted.

**Exact limit.** An *externally correct* finder for the T-certified uniqueness promise supplies a true open universal implication in U, not necessarily a theorem of T. A failed call in that case identifies the next *semantic* cap only in standard arithmetic (or U models); the guarded EF writer is not licensed by mere standard truth. We cannot conclude hardness at some fixed T-capped k implies ordinary external FP hardness at certified uniqueness. What follows is that a T-verified solver for certified uniqueness cannot exist if some T-certified fixed-k search class is externally hard or has an undecided seed in an appropriate T-model. This is a verified collapse, not an unverified complexity-class collapse. For a local variant, additionally supply an actual checked EF correctness certificate for the specific S-call guarded implication; the same descent works, charging and retaining that certificate. No uniform way of obtaining such certificates is given.

The T+¬Dec branch [L104b](cycle104.md) offers D(e,k,F) returning a witnessed H tuple, valuation or EF refutation. Under that hypothesis, an analogous capped descent can use D on G_j: if tuple, stop with genuine H answer; if valuation project; if proof lower the cap. But D can already solve or refute arbitrary F conditional on no H exit. Thus this use yields only the **same** disjunction, not a certified isolation scheme for SAT alone. An externally correct universal refuter by itself returns a witnessed missed formula of its own choice. Unless its answer is forced into a supplied candidate's witness relation by a separate reduction, it does not supply the needed local S-correctness proof or cap-decrement proof. Using an unrelated witnessed miss as the unique witness of a new formula would leak that answer and would not give a reduction projecting to the hard original F. If D returns an F witness, printing a formula fixing that assignment also trivially certifies uniqueness but does no work toward isolation or hardness. This distinguishes a proof-producing branch with a genuine H exit from unconditional certificate generation.

## L248c · Necessary complexity consequence of deterministic certified list isolation

Suppose the sufficient principle from L239b holds for fixed standard k: a deterministic FP routine on any SAT formula F produces a polynomial total encoded-size list (F_i,π_i) with each π_i certifying at most k solutions for F_i. Whenever F is satisfiable some F_i is satisfiable, and every solution of F_i is efficiently mapped to a valid solution of original F. Then NP ⊆ FewP (where FewP means acceptance by at most polynomially many accepting computation paths).

Indeed, for SAT, deterministically compute the list, use precisely one fixed-width nondeterministic index field for a valid index, guess the canonical fixed-width assignment of F_i (no superfluous bits), check it, project, and verify the projected F-solution. For each i there are at most k passing guesses by EF soundness, so at most k times polynomially many list entries total accepting paths. SAT unsatisfiable implies no accepting path by the projection verification; satisfiable implies an accepting path by coverage. Composing the usual deterministic Karp reduction from an NP language to SAT preserves the polynomial path bound. No need to guess π_i (the list is deterministic) or guess nondeterministic encodings of the same assignment. If additionally exactly one index is positive on every positive F and k=1, the same proof gives NP ⊆ UP (so NP=UP). In the original list case several different indices can be positive, and only FewP follows, not UP. A reduction with a polynomially bounded ambiguity promise but no explicit EF proof is also enough for this argument if the ambiguity bound is genuinely sound on every accepted candidate, but not enough for T-cap persistence.

This identifies an additional nontrivial necessary consequence of deterministic certified isolation. P≠NP alone is not a proof of NP⊆FewP. The converse from NP⊆FewP is not established: a polynomially ambiguous verifier only gives a semantic cap, not uniformly produced EF proofs or fixed-k capped subinstances. Trying sorted tuple sizes j≤m for a known polynomial upper bound m does not solve this: for r actual solutions there are binom(r,j) sorted tuples, so only j=r is the unique full list, j>r empty, and j<r has many tuples. The certificate of upper bound m alone ensures at most one only at j=m. Blindly trying all j as "certified" outputs can violate the cap and would invalidate the accepting-path argument. Section b fixes this obstacle exactly if a **T-verified** certified-unique solver can supply the successive absence certificates; the outer certified hardness premise does not include such a solver.

This is a rigorous obstruction, not a separation of NP from FewP, nor a relativizing impossibility claim. No lower bound on all formula-dependent deterministic list isolation methods is proved. The possibility remains that the actual native refuter forces a low-ambiguity family in a way not available from self-reducibility alone.

## Comparison and next decision

L239 defines the exact hard capped hull condition. L248a removes every fixed cap >1 from its U existence question by using **true open** conditional checks; L248b identifies exactly what extra verification allows the analogous proof-priced descent in the T version. L226b/X230/L231 rely on actual EF proof prices and total bounded-domain collection; the U construction is not a drop-in substitute in those arguments. Parent §§608,611,612 concern compatible extension targets, proof-price interval selection, and long-proof cases, not the fixed finite capped-search hierarchy. Compare [Z227](../Z/cycle227.md)'s shortlex-first proof: it has a stronger public certificate for earlier proof exclusions, but the current descent needs only refutation of the absence of a complete sorted assignment list. Z227 and L104b retain the H-tuple escape clause. Neither provides a uniform standalone T-verified uniqueness finder from P≠NP, nor refutes such a finder.

No priority claim. Next attack: exploit negative proof production on actually **certified** unique formulae as a smaller target than universal D, or force the legal H selectors to preserve and reveal enough about the exact ambiguity of one chosen SAT seed. To derive independence still requires a genuine contradiction to the verified or unrestricted first selector, not only a conditional collapse of capped seed constructions.

## Finite control

Checks the descending tuple-count property and the unique full-list union argument for finite sets. It does not verify EF writers, native proofs, or complexity-theoretic premises.

```python
from itertools import combinations
from math import comb
checks=0
for n in range(1,7):
    universe=range(n)
    for r in range(n+1):
        for S in combinations(universe,r):
            for k in range(max(1,r),n+1):
                cap=k
                while cap>0:
                    lists=list(combinations(S,cap))
                    assert len(lists)<=1
                    if lists:
                        assert len(lists)==1 and cap==r
                        assert set(lists[0])==set(S)
                        break
                    assert r<cap
                    cap-=1
                    checks+=1
                for j in range(r+1):
                    assert len(list(combinations(S,j)))==comb(r,j)
                for j in range(1,r+1):
                    for A,B in combinations(list(combinations(S,j)),2):
                        assert len(set(A)|set(B))>=j+1
print("L248",checks)
```
