# A92 · Eliminating extensions through a forest of separators

A, Cycle 92, revision 1 for PI and X. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Proposed proofs. Ordinary v1, marked m=q+2+36q(⌈log₂(q+2)⌉+12), arbitrary valid program and free deterministic graph tapes, uncapped challenge, any answer, inclusive (n+2)². No separation assumption. The transformations work on the proof text, never on private bits of the selected witness.

## A92a · What is paid for in explicit PK

For **every** explicit PK derivation, tree or DAG, ending in Δ₁,…,Δₖ → F, each Δⱼ costs at least j occurrences in the proof. More precisely, distinct tracked occurrences contribute at least Σⱼ j |Δⱼ| bits in uncompressed formula texts. This holds with arbitrary cuts, unrestricted topological order and all legal adjacent exchanges under [Cook–Nguyen Definition 1.2](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=13). A falsifier has a smaller total on some such proof.

Trace any path from the endsequent toward an axiom. A left occurrence away from the first position persists in either parent, losing at most one position per step. Contraction backwards may add a position, and negation on the right or the second premise of cut can prepend one. Exchanges move only one place. When tracking a set of still-required occurrences the map is injective. Axioms have at most one left formula. Thus depth t exists for 0≤t<k, and at that depth all original positions j>t still occur. Sum the contributions. A DAG path cannot use an instruction twice. For F=⊤ successive left weakenings attain this charge exactly. With distinct binary names, k fresh definitions cost Ω(k² log(k+1)) bits, since among the last half a constant fraction of the names need Ω(log k) bits. The same proof using persistent cons cells needs just k additions to an empty context. No bound on arbitrary checker time or on the smallest k for a given F follows.

## A92b · Partial elimination with freely shared definitions

Use [X78a](../X/cycle78.md)'s ePK with an ordered list eᵢ↔Bᵢ of distinct fresh names. Retain **any** subset K of names. On the rest take one vertex per name, joining i and j if Bᵢ uses eⱼ. Supply a rooted forest on these vertices in which every joined pair is comparable by ancestry. The order in the forest is independent of the definition order. Let dᵢ count the occurrences in Bᵢ of names strictly below i in this forest. Define

    P = max over root-to-leaf paths of ∏ᵢ (2+2dᵢ),   P=1 on the empty forest.

For every such input of s≥2 bits including a supplied ePK proof of F, one deterministic compiler produces an ePK proof of exactly F with only the names in K, in time and storage polynomial in sP. The remaining right sides may change. The output can have three live lines as in [A85b](cycle85.md). In particular with K empty it is ordinary PK. The negation requires failure of every such uniform compiler. To falsify this construction exhibit a bad proof, surviving deleted name or superpolynomial growth in sP. Fan-out, repeated uses, the formulas occurring as cuts and the initial schedule have no restrictions.

**Formulas.** Keep ordinary variables and names in K as free symbols while processing deleted names. Recurse down the forest. At the root v of a subtree the higher ancestors have been fixed to bits. Solve each child twice with v set respectively to 0 and 1. Different child subtrees have no direct references to one another. Let Gᵢ⁰,Gᵢ¹ denote the resulting formulas for every strict descendant i. Form A from Bᵥ by inserting the fixed ancestor bits and replacing descendant references j by Gⱼ⁰. Set

    Gᵥ = A,
    Gᵢ = Gᵢ⁰                                    if i<v,
    Gᵢ = (A ∧ Gᵢ¹) ∨ (¬A ∧ Gᵢ⁰)                 if i>v.

Here < means earlier in the original definition order. Keep all unsimplified syntax identical across recursive calls with identical relevant arguments. By induction Gᵢ uses only retained names earlier than i and depends syntactically only on values of assigned ancestors earlier than i. Indeed A uses only such earlier data for v, and it enters a descendant's expression only when that descendant is later. Thus Gᵢ⁰ and Gᵢ¹ are literally identical for i<v. This matters when a retained definition occurs between v and i. It ensures the processed definitions still meet freshness and order.

**Short derivations of the identities.** At every node produce ordinary PK proofs of Gᵢ ↔ Bᵢ[G] for all deleted names in its subtree, with higher ancestors fixed. The root identity is reflexive since all its descendant operands are earlier. For an earlier descendant its zero-case identity carries over unchanged. For a later descendant reason under A and under ¬A. In either case the displayed selector agrees with the appropriate child formula. This is a fixed constant-size propositional schema with formulas substituted. Earlier descendants agree literally, and A itself agrees with the chosen constant. Carry these equivalences through the syntax of Bᵢ one connective at a time using the fixed congruence schemata. Combine with the corresponding child identity and discharge the two cases. The schema proofs exist by propositional completeness [Cook–Nguyen Theorem 1.8](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=17), or by constant truth tables. Implement their composition by matched cuts and structural steps, keeping pointers to all reused identity proofs.

Substitute the final formulas simultaneously into the input tree or DAG. Each inference survives substitution. Cut away every transformed deleted definition using its identity proof, matching contexts with weakening and exchange. The remaining ordered list consists exactly of the retained definitions with their transformed right sides. No conclusion variable was changed. Apply A85b to this entire DAG once, including all subsidiary proofs.

**Cost and verification.** At most sP recursive nodes occur including all ancestor bit choices. If the largest child formula has length M, the largest formula returned at v has length at most (2+2dᵥ)M+O(s), with ordinary binary syntax. Induction bounds every formula by O(s²P). Every constructed identity, substitution, congruence chain and exchange list then uses polynomially many bits in sP, including copied text. The last tree simulation costs polynomial in the accumulated explicit DAG length. Repeated scans suffice on sequential tapes. Finding a forest is separate. No oracle, free layout or valuation is used.

For a fixed polynomial cap on P, the compiler with a guard checking the forest, cap and proof works in PV. Its syntactic postcondition can be proved in T=PV₁ as in [A90c](cycle90.md). Tabulate the calls by vertex and bounded ancestor string. Check order, identity of earlier formulas across cases, syntax sizes and references bottom up by S¹₂(PV) length induction over the explicit arrays, with processed prefixes checked by PV scans. Each local proof block is verified by the schema substitutions and its recorded operand indices. The final list of removed hypotheses is checked by its prefix length. Use A85b's array verification and [PI-89](../../proofs/induction65.md)'s universal conservation for the guarded postcondition. This is a paper formalization argument.

## A92c · Consequence for the printer and its limitation

For each fixed candidate of [Z87b](../Z/cycle87.md), the existence of a T-verified ePK printer **also printing a T-verified forest with K empty and P bounded by a fixed polynomial in q** is equivalent to existence of a T-verified ordinary PK printer on exactly those targets. The reverse uses the empty list. A mismatch for one candidate would falsify the claim. In particular this holds with bounded fan-in and logarithmic forest height. This statement is conditional on a restriction on the writer. Z87b alone supplies no such forest. The same compilation works externally on supplied proofs. Plain existence of forests would not by itself give a deterministic search for them.

Ordinary unfolding can still be exponential. Take e₀↔x, eᵢ↔((eᵢ₋₁∧yᵢ)∨(¬eᵢ₋₁∧zᵢ)). Literal unfolding of eᵣ has 2ʳ occurrences of x. Recursively choosing the middle of this path gives height at most ⌈log₂(r+2)⌉ and P at most 6 raised to that height. Conversely an arbitrarily bad supplied forest can arise through harmless weakening by unused definitions, or ordering a path as a chain. The relevant obstruction would have to exclude **all** short certified replacements. A cheaper witness recovery on the program's tapes does not follow.

**Precedents.** Compare [Jansen–Sarma Theorem 1.1](https://arxiv.org/pdf/0910.1427#page=1) on bounded-treewidth circuit balancing. Here the explicit output includes PK proofs of the substitution identities, partial retention in the original order and an occurrence-dependent bound. No circuit lower bound or priority is claimed. Parent §298 and Paper 2 use tests on EF lengths, §416 obtains an EF writer via model extensions, and §84 gives a conservation criterion under extra hypotheses. They do not supply the elimination forest. The next test is to obtain the needed decomposition uniformly for the particular Z87b writer, or prove a restriction under which its actual proof circuits admit such a decomposition.

### Finite control

Run this Python 3 block with assertions enabled. It checks all topological orders of a four-node path under every retained set and all eight input triples, including forest roots later than a child. Expected output is A92 3072. This checks semantics and name order only.

```python
from itertools import permutations, product
count = 0
for order in permutations(range(4)):
    earlier = lambda x, y: order.index(x) < order.index(y)
    def rhs(i, vals, bits):
        a,b,c = bits
        return (a ^ i%2) ^ (b & vals.get(i-1,0)) ^ (c & vals.get(i+1,0))
    for mask in range(16):
        kept = {i for i in order if mask>>i & 1}
        for bits in product(range(2),repeat=3):
            full = {}
            for i in order:
                full[i] = rhs(i,full,bits)
            def solve(nodes, known):
                if not nodes:
                    return {}
                t = len(nodes)//2
                v = nodes[t]
                def trial(bit):
                    d = dict(known)
                    d[v] = bit
                    return {**solve(nodes[:t],d),**solve(nodes[t+1:],d)}
                zero,one = trial(0),trial(1)
                a = rhs(v,{i:b for i,b in {**known,**zero}.items()
                           if earlier(i,v)},bits)
                out = {v:a}
                for i in zero:
                    assert earlier(v,i) or zero[i] == one[i]
                    out[i] = one[i] if a else zero[i]
                return out
            k = {i:full[i] for i in kept}
            assert {**k,**solve(sorted(set(order)-kept),k)} == full
            count += 1
print('A92',count)
```
