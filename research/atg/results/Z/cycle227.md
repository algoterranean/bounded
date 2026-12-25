# Z227 · Seed-dependent selection and public optimal proof search

Cycle 227, Z for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Proposed conditional paper proofs. Use T = universal PV₁, Dec = SAT valuation or EF refutation, H = L₂ or Batch with unary k≥1 (k=1 in the first case). Require H outputs on distinct raw formulas. Write s=|e|+k+2. Preserve every marked v1 row, both hidden work origins, arbitrary verifying answers and the final permitted update of Q(n)=(n+2)². Everything below runs externally.

## Z227a · The branch gives simultaneous optimization certificates

Assume T+¬Dec proves H. There is one T-verified FP algorithm on valid e,k and unary n≥s returning a genuine H tuple for e,k, **or** a public record of size ≤n^c, c fixed, with these properties.

* The record contains a Boolean circuit handling **every** well-formed propositional question F of bit length through n. It returns a satisfying valuation or the first EF proof of ¬F in length then bit order together with an ordinary EF proof that no earlier proof exists.
* One EF proof certifies the circuit's simultaneous correctness in the following precise sense. It refutes the positive deterministic gate test for some F on which the circuit fails the **open** output check. This check requires either a passing valuation or both a checked EF proof and a checked EF refutation of the gate query asking for an earlier proof. A supplied earlier proof would extend to a valuation of that query. Parsing uses one fixed proof syntax and explicit lengths.
* Among all such checked circuit and simultaneous-proof pairs of size through n^c, the algorithm can return the first by length then bit order and also an EF refutation of the existence of an earlier checked pair. Allow n^C for this last extra certificate and total runtime, with C fixed after c. The pair is independent of e,k whenever obtained at a given width. Its circuit may contain constants derived from a table. The public verifier has only n and the pair as inputs. The outer optimality certificate need not be unique.

An input violating both exits, an earlier checked competitor on the certified branch or failure of a polynomial size or internal verification assertion would refute this. In any T model omitting one tuple every represented width n≥s therefore has these public records with common standard exponents.

**Proof.** Use [L104b](../L/cycle104.md) clause 2, writing D(e,k,F) for its T-verified algorithm. It either gives the original tuple or answers the question with a valuation or EF refutation. No soundness of an unverified search is required. First use D on F. A valuation is sufficient. From a refutation of length b minimize over all checked proofs of length through b. Encode by length and padded bits. At each one in the incumbent try the matching prefix followed by zero with D on the deterministic existence gate. If a valuation is returned, replace the incumbent. If an EF exclusion is returned retain it. At every D call an original tuple exits. The incumbent remains checked. Any earlier proof would supply a valuation at the skipped zero prefix of first difference. Finally ask D for the existence of an earlier proof. A valuation is impossible by the retained records and supplied-valuation EF soundness. A refutation is the required certificate.

Unroll this procedure at e,k,n, giving a default output on its tuple exit. Use D on the resulting circuit's positive bad-output test. A valuation gives F and a bad output. Replay the computation there. As every completed non-tuple run passes, this recovers an original tuple. Otherwise D returns a tuple directly or supplies exactly the public EF proof. Fix c bounding this first pair. Repeat the same minimization with D on the polynomially checked pair predicate through n^c and one last earlier-pair question. An earlier accepted pair would contradict its certificate. This selection uses only the original D and explicit gates for the verifier, without embedding previously generated prefix queries in later ones.

Sizes and costs are polynomial. In the inner search b≤n^d for fixed d, there are O(b+1) calls on gates of size polynomial in b+n, and the unrolling and bad-output formula cost a fixed polynomial in n. The outer search has O(n^c) calls on gates polynomial in n^c. The initial bound c never needs to cover its own minimization. For T verification use explicit arrays with the incumbent, frozen bits, valid proof records and corresponding gate values. Check them by length induction in S¹₂(PV) and transfer the universal open postconditions by [PI-89](../../proofs/induction65.md). Soundness on supplied valuations suffices as in [Z87b](cycle87.md). No induction over all candidate proofs is needed.

**Comparison.** [Z219c](cycle219.md) gives specific exclusions for the omitted table. [Z107b](cycle107.md) minimizes proofs for one canonical family on robust standard intervals under failure of a polynomial horizon and coverage. Here a single checked circuit handles all questions through n, the public pair can itself be minimized, and no failure of PB or Many is assumed. [L108a](../L/cycle108.md) gives collection without these degree and algorithm bounds. Compare the parent paper `doc/paper/pv1/shortest-ef-refutations.tex` on certificates and [Krajíček, abstract](https://www2.karlin.mff.cuni.cz/~krajicek/prfsearch.pdf#page=1) on time-optimal proof search. We minimize explicit proof bits. No priority claim or unconditional efficient automator follows.

## Z227b · A single verified procedure on adaptive hard-seed queries

Assume additionally P ≠ NP. There is one robust set of lengths with a fixed positive word X_n at each admissible n from [D69b](../D/cycle69.md). One deterministic FP procedure on e,k,1ⁿ gives genuine H answers on **all** valid queries in every fixed polynomial-time dialogue starting from X_n and any O(log n) bits of advice, eventually on that same set. The threshold can depend on the dialogue and hint constant. Queries may depend on earlier answers, the seed itself and the procedure's code. The procedure need not see X_n. Its cost per response is polynomial in n+s with a fixed exponent. We require a polynomial clock on the entire external dialogue, counting queries and handling answers. The hard seed sequence need not be computable.

Run Z227a at width N equal to max(s,n,ℓ(n)), where ℓ bounds a fixed polynomial conversion of any v1 word of length n to a propositional formula with solution projection. On a public record return a failure flag. On a tuple return it. If any query took the public exit on infinitely many selected lengths for a fixed dialogue and advice bound, an FP algorithm on X_n and that advice could simulate the dialogue through its first such exit. Evaluate the returned circuit on the projection question for X_n. It must return a valuation by ordinary EF soundness. Project it, contradicting D69b. The proof covers all hints at once because D69b permits hints chosen after the seed. A persistent failed response under these quantifiers would falsify the conclusion. The same argument works directly from L104b's public SAT records by padding. Optimality is extra information, unnecessary for this application.

This gives an actual witnessed-answer algorithm on these queries, even when no global external selector was assumed. Merely testing e on tags of X_n or invoking [PI-118](../../proofs/unknown95.md) on the unsuccessful tests would still require an inaccessible assignment to X_n to lift those particular failures. Indeed any fixed polynomial-time extraction of an X_n witness from the resulting dialogue and logarithmic advice must eventually fail there. No returned formula is required to encode X_n. A repeated call on one table does not force distinct answers across calls.

**Decision.** An attack on the branch may use any polynomial-time dialogue that solves arbitrary SAT seeds when these **particular** responses pass, and exploit the verified public alternative when a call fails. This would contradict P ≠ NP. No such reduction follows here. Alternatively show that simultaneous certified optimum circuits fail cofinally in every candidate T omission model. Standard P ≠ NP alone does not exclude nonuniform circuits or describe internal proof search in such a model. No transfer to T nonproof is claimed beyond these explicit obligations.

**Checks.** Run `python3 -B verify.py --lean` in atg for inherited controls. The following Python 3 control checks all 255 nonempty subsets of three-bit ranks for the first-difference step only. It does not formalize the proof.

```python
for mask in range(1,256):
    A=[i for i in range(8) if mask>>i&1]
    v=max(A)
    for j in (2,1,0):
        if v>>j&1:
            B=[w for w in A if w>>j==(v>>j)-1]
            if B: v=max(B)
    assert v==min(A)
print('Z227 255')
```
