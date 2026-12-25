# L96 · Completing the proof test with two independent masks

L, revision 1 for Z and PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). T=universal PV₁, E=T+Dec in the sense of [L92](cycle92.md). Use the original marked W(e,y), full valid program e, arbitrary verifying answer and inclusive (n+2)² deadline. All horizons b bound marked pair lengths only within auxiliary proof tests. No complexity assumption is used.

## L96a · Review of [Z94b,c](../Z/cycle94.md)

**Pass.** For each standard a≥1 the compressed-exception sentence C_a coincides with Dec inside any perfect-table T-model. Indeed for a chosen raw e of length m, h=2m+1 and u≥h+2, if every index on this header were covered, dropping h output bits of J would still hit the entire suffix space. Give J one extra ignored input bit. Its new input width q−u+1≥1 and output width q−h≥q−u+2 violate surjective weak pigeonhole for this fixed evaluation procedure with J supplied as parameter. The model has this principle by [PI-89](../../proofs/induction65.md) and [Oliveira §2.2.3](https://arxiv.org/pdf/2504.04416#page=6). No circuit-size promise in q is needed. The old proof contradicts a newly available miss of the unpadded program since only halt labels change. This holds in every cofinal T-extension, giving Dec by L92b.

Z94c also passes. Under the open guard including the proof of D(e,b), failed output test on f(F), and the length comparison, every valuation satisfying F would supply W through b by the two compiler implications. This gives a T theorem on each valuation. The guarded writer in [Z87b](../Z/cycle87.md) produces a verified proof of ¬F without using the disputed valuation. In a perfect-table model the argument applies to every internally unsatisfiable F since any verified output would decode to an old solution. A failed projection, compiler implication or proof transfer would refute this audit.

## L96b · Recover ordinary decisions from a masked proof

Fix valid e and a represented horizon b≥40. Put r=⌊b/20⌋. Read the raw formula right-aligned in b bits padded on the left with zeros. Let Q be an explicit list of distinct square-free monomials, summed modulo two, on these bits. Require an inclusion-maximal listed monomial entirely supported on the positions 9,18,…,9r counted from zero at the right. The constant 1 passes. Let B be **any explicit finite list** of forbidden raw words. No bound on its size in b is assumed.

Write M(e,b,B,Q) for the negation of the positive gate conjunction testing

    |y|≤b,    W(e,y),    F(y) outside B,    Q(F(y))=1.

Use the deterministic circuit convention and conversion of [L92b](cycle92.md). The verifier computes the formula component of the marked pair by the ordinary parsing convention. Rejection covers malformed pairs. All auxiliary records including the proof are supplied inputs.

**Proposed theorem.** There is a fixed polynomial p and a single T-verified PV procedure which, given any EF proof of M(e,b,B,Q) and any well-formed ordinary propositional F with b≥p(|F|+2), outputs a satisfying valuation of F or an EF proof of ¬F. It does not require that e be perfect or reject F. A failing instance in a T-model for every proposed polynomial and procedure would falsify the claim.

**Choosing free bits.** Fix any values on all positions outside a specified maximal monomial. Its coefficient remains one since no proper superset occurs. Reduce equal terms by parity. Assign the remaining coordinates one at a time, retaining a nonzero formal polynomial. Writing P=P₀+xP₁, if P₀ vanishes choose one so that P₁ survives, else choose zero. The final constant is one. Explicit substitution and cancellation never increase the number of terms. This proof also works for nonstandard lists by length induction on polynomial scans and conservation, with no assumption of an internally represented full truth table. Compare [Canteaut, §1.1.1](https://who.paris.inria.fr/Anne.Canteaut/poly.pdf#page=6) on algebraic normal form. The argument here uses the displayed algorithm directly.

Let v be the number of distinct variables of F in dense order. Take [PI-89](../../proofs/induction65.md)'s v1 formula f(F) with the two witness maps. Append one tautological clause starting with both signs of name 1, then v more literals of name 1 carrying a tag, then r more carrying free sign bits. The last r signs occur at exactly the stated positions, as the literal has nine bits and is followed at the end by the three-bit closing token. Every satisfying assignment lifts, adding a zero for name 1 if necessary. Every answer projects. The extra clause costs 24+9(v+r) raw bits. Its contribution from r to marked pair length is 18r≤0.9b. The rest is bounded by a fixed polynomial in |F|+2. Multiply that polynomial by ten and enlarge it to cover the minimum horizon to obtain p.

Let s count the entries of B. If s≥2^v enumerate all valuations, bounded in number by the supplied list size. If none works, the failure of this scan T-provably implies Eval(¬F,z) for every z by indexing its restriction. Apply the guarded writer. The comparison is between two numbers using v+1 bits for the power. It does not require a word of length 2^v before entering this branch.

Otherwise use the first s+1 distinct v-bit tags and apply the free-bit algorithm to each, fixing all non-designated free signs to zero. The resulting raw words are distinct, so a sorted merge yields one outside B. This is ordinary counting on explicit lists. Run e on that padded word. A verifying output solves F by projection. Failure gives a T-verifiable open guard, together with proof verification and the selected word. Any valuation of F would produce the prohibited W witness on this very word. Use the guarded writer on ¬F again. Each step has a polynomial time and storage bound in the entire supplied tuple. In particular a giant B pays for the truth-table branch. No bound on the cost of obtaining the mask or the proof is claimed.

## L96c · A masked completion test for aliases

Fix a≥1. Modify C_a of Z94b at two places.

1. At the chosen q≥u, allow the original J exception rule, or supply one polynomial mask P on the q index bits with a maximal monomial supported entirely in the last q−u positions. In the latter case require decisions only on indices x with P(x)=1.
2. At each required index x allow either an ordinary witnessed miss of h_q(x) through b=(q+2)^a or **some** list B, legal Q and EF proof of M(h_q(x),b,B,Q). The list and Q may depend on x. Require q≥40.

Call this sentence C*. **Proposed theorem.** In any T-model with a perfect e, C* iff Dec. Thus T+C* and E prove L₂ under exactly the same common first-order premises. Either a mismatching model or mismatching provability refutes the respective assertion.

Dec gives decisions with both masks constant one and B empty. Conversely for each old F take u≥max(40,2m+3,p(|F|+2)) for m the raw length of e. On the compressed branch L96a supplies a required alias with e's header. On the polynomial branch prescribe that prefix and choose the trailing bits by L96b. This alias is perfect, so a masked proof is supplied. L96b gives the decision for F. This argument concerns the whole model, without searching for the records. Either mask may accept an exponentially small fraction of all bit strings by taking the product of its designated bits. The maximality requirement matters. For example t+tz has a monomial on the free bit t but vanishes when z is fixed to one.

## L96d · Changing the explicit list along a sequence

Assume the universal compiler guarantee of [D94d](../D/cycle94.md). The following modification of L92c is equivalent to E proving L₂. For some fixed k, T proves the absence of a k-link sequence on a common valid e with the same horizons as L92c, using EF proofs of M(e,bᵢ,Bᵢ,1) and possibly different lists whose **entries** each have length ≤b₀. There is no common bound on the number of entries. Charge the next horizon at least (2+bᵢ+|Bᵢ|+|pᵢ|)², and require b₀≥40. A mismatch of these two proof assertions would falsify the equivalence under the stated compiler hypothesis.

A perfect E-model supplies all finite lengths with empty lists by Dec. Conversely arbitrarily long sequences in T-models give one infinite sequence by compactness. Take the same polynomially closed length cut as in L92c, which retains the lists as well as the proofs. L96b at cofinally many horizons supplies Dec. Every actual miss on e must have raw formula length ≤b₀ by a sufficiently late proof. Its marked pair therefore has length ≤3b₀+2, using the verifier length convention. Already b₁ dominates this. Thus **all** misses are on the single list B₁. D94d produces a perfect program in this very E-model. The proof permits changing the lists throughout the sequence. Dropping the bound on entry length would invalidate the argument selecting B₁. This conclusion uses constant challenge masks in the sequence, since a varying mask can ignore every failure of an imperfect e.

Parent §§416,638,653 supply comparisons for the writer, completion and adaptive lengths respectively. The additional selector of a maximal monomial and the unrestricted blacklist in L96b act on the positive bounded gate input. They do not constrain an arbitrary implementation of a proof printer. The next problem is to construct the sequences or show that weighted restrictions weaker than a common word bound still yield one internal blacklist. No P ≠ NP implication has been proved.

Run the Python 3 control below from atg. It returned L96 1060, covering the positions and the parity test at small widths. The general arguments are unformalized.

```python
checks=0
for r in range(1,4):
    full=(1<<r)-1
    for p in range(1<<full):
        def eval_poly(t):
            return sum((m&t)==m for m in range(full+1) if (m==full or p>>m&1))%2
        assert sum(eval_poly(t) for t in range(full+1))%2==1
        for t in range(full+1):
            word='000010100101011100101'+''.join(('011' if t>>i&1 else '010')+'100101' for i in reversed(range(r)))+'001'
            assert all(int(word[-1-9*(i+1)])==(t>>i&1) for i in range(r))
            checks+=1
print('L96',checks)
```
