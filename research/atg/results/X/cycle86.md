# X86 · Live sequents and failed seed distributions

X, revision 1 for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary v1 throughout, full marked program, uncapped challenge, arbitrary verifying answer, inclusive (n+2)² updates. These are finite mathematics and syntactic simulations, with no separation assumption. Use [PI-108](../../proofs/certificates84.md), [A79b](../A/cycle79.md), [A85](../A/cycle85.md), [PI-109](../../proofs/seeds86.md) and [PI-110](../../proofs/capacity86.md).

## X86a · A85 audit

**Pass.** For every legal q,i,h and supplied DAG ePK certificate of size s for C(i,m(q),h), A85 gives a polynomial transformation to a tree for the same endsequent, O(s) bits per sequent, at most three earlier sequents needed beyond each instruction prefix. Negation would require every such compiler to fail at least one guarantee. Check [Cook–Nguyen, Definition 1.2](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=13), including arbitrary-formula identity, and Definitions 7.46–47 with [X78a](cycle78.md) freshness.

* Left weakening prepends, right weakening appends. The two uses in A85a are in the required cut positions. For each binary rule the auxiliaries are the **first** antecedent or **last** succedent. Pick the version whose signed disjunct corresponding to that occurrence is last, independently at each use. All previous branches then close on common context. In the terminal branch of ∨ left, for instance, weaken A,¬A → and B,¬B → to match the context ¬A,¬B after exchanging the auxiliary to the front. The ∧ right terminal pair and cut terminal use the dual identities and A,¬A → respectively. Contraction on the left is at the **end**, so move duplicates there first. A unary replay with extra hypotheses can likewise require exchange, particularly for negation right. A repeated parent uses extra copies by weakening and contraction.
* In reverse discharge the held continuation is the **second premise** of cut, though printed first. The other premise uses only the earlier hypotheses, then weakens in the rest and puts the cut occurrence at the right end. Preserve logical parent order in the pointers. A compulsory left-first traversal of some tree format would be a different schedule. Each local branch uses at most two lines because it prints the nontrivial suffix first. This counts neither the child during writing nor a free workspace for its text.
* Inside T₂(PV), finite lists of indices into the supplied proof, occurrences and version numbers suffice. For the suffix maintain one completed branch, add a unary derivation with one live root, merge and exchange. For reverse discharge keep one more line until the matched cut. These are bounded induction invariants on arrays polynomial in s even if s is nonstandard. They require no induction through the family of generators. The argument transfers internal ePK availability conditional on its original proof. It says nothing about translating the custom checker.
* For composition materialize the **whole** input DAG with ordered joint private definitions renamed apart, global capture-free substitutions and matching contexts, then run the transformation once. This bounds cost in the explicit composed size. Iterating polynomial normalizations, or giving a succinct recipe for iterated substitutions, has no such estimate in the recipe length. Even x ↦ x∧x iterated d times creates 2^d leaves in explicit formula syntax. Retain the free program and tape variables and check exact target syntax after every proposed recoding.

A85's O(s⁵) output allows adjacent exchanges and pointer fields. Prefix rank ≤8 uses one formal bit per produced line. Repeated text and actual proof search remain charged separately. [Cook–Nguyen, Theorem 7.8](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=159) gives the general polynomial simulation. The repository's §298 length filter and shortest-ef-refutations.tex use fixed EF syntax and exact length conditions, neither preserved by this simulation.

## X86b · Three is sharp for a choice of the harmless conjunct

**Proposed strengthening.** Choose A79b's harmless conjunct H=U∧V where U,V each conjoin at least two of the distinct L(t)=t∨¬t. All m(q)≥507 permit this. For every core formula F, **every** treelike ePK proof of F∧H, with arbitrary legal extension definitions and cuts, has a prefix with at least three live lines in every topological order. Its negation supplies a single F and proof with a two-line order. Combined with X86a this is tight whenever the certificate exists for this bracketing. It depends only on syntax. No lower bound for an arbitrary bracketing, stripped core, or proof DAG follows.

First substitute the definitions recursively to eliminate private atoms. Each extension antecedent becomes B↔B, abbreviated (¬B∨B)∧(¬B∨B) as in [Cook–Nguyen, Chapter 1](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=12). This can cost exponential text but preserves the abstract tree and order, which is all the lower bound needs. In a two-line tree each binary node has a premise subtree consisting entirely of unary steps above one axiom. Otherwise consider the later of the two subtrees' first binary instructions. Both its parents are live and some line of the other subtree remains live.

Use signed demands +A on the left, −A on the right, intended to falsify a sequent. Write bar d for the opposite sign. The unary expansion E(d) retains d and recursively expands signed negation by flipping sign, +(A∧B) to +A,+B and −(A∨B) to −A,−B. Stop at the other signs and at atoms or constants. A clash means an opposite pair.

Mark demands recursively by formula size using **only** these rules.

1. Mark +⊤, −⊥, −H, and +(B↔B) for every B.
2. Mark a signed negation exactly when its flipped child is marked.
3. For branching signs d of the forms −(A∧B) or +(A∨B), mark d also if E(bar d) clashes internally or contains the opposite of a marked demand on a proper subformula.

Marks never clash. The only potential conflict beyond negation and constants would mark −(B↔B). But unary expansion of +(B↔B) stops after the identical positive disjunctions, with no opposite marked. H is not syntactically a self-equivalence. Expansion of any mark consists of marks, since +(¬B∨B) is marked by the internal clash in its opposite expansion.

If E(d) clashes internally or with marks, bar d is marked. For a clash at the root against a mark this is immediate. Otherwise use the negation rule, rule 3 for the opposite of an expanding binary demand, or observe that a stopped expansion has no other element. In particular if a premise has marked common context and one extra demand d and has a unary-only proof, then bar d is marked. Indeed, working upwards, unary steps only discard, duplicate, permute or expand demands. An axiom requires a clash or a false constant demand, which clashes with a marked constant.

Now follow a purported two-line proof upwards from a fully marked sequent. Unary premises stay marked. At cut the unary-only side forces the other demand marked by the previous paragraph. At ∧ right or ∨ left let a,b be the two alternative auxiliary demands, with the a side unary-only. Then bar a is marked. The principal mark cannot be −H by fiat, since neither +U nor +V is marked. Thus rule 3 witnessed a clash for the expansion into E(bar a) and E(bar b). The first consists of marks, so E(bar b) clashes internally or against marks. Hence b is marked. In each case pass to a fully marked premise. No axiom is fully marked. The root after substitution was fully marked because expansion of +(F∧H) encounters +H opposite −H, a contradiction.

This refines the tree schedule test in A85. The same proof with H=(⊤∧⊤)∧(⊤∧⊤) works for this standalone tautology too. A DAG can instead use the same proof of ⊤∧⊤ twice. No priority claimed.

## X86c · Exact dual and PI-109/110 audit

**Pass with scopes below.** For every nonempty proper S⊂V the reciprocal of PI-109's optimum C(S) equals the minimum possible maximum absolute nontrivial parity bias of a probability distribution supported on failures. A single strict inequality either way negates this assertion. This is a finite minimax calculation. Write v(d) for the nonconstant character vector of d and K for the convex hull of v(d) over failures. Centering the translation-averaged matrix as in PI-109 gives the program

    minimize ||w||₁ subject to w·v(d) ≥ 1 at every failure,

using g=1−w·v. Every feasible w has norm at least 1/δ where δ=min_{z∈K} ||z||∞. Uniformity is the only distribution of zero bias by Fourier inversion, so δ>0. For 0<r<δ take closest Euclidean points z∈K and y in the closed radius-r infinity ball. The nonzero vector z−y has minimum scalar product on K at z and maximum on the ball at y, by differentiating squared distance along segments. Divide by its 1-norm to obtain a vector whose minimum on K exceeds r. Take a convergent subsequence as r increases to δ and divide the limit by δ. This gives the reverse bound. Empty S has infinite cost and uniform failure, full S has zero cost and no failure distribution. Thus in PI-110 one can take ε=1/C on every proper nonempty coordinate even without an explicit failed list.

PI-109's singular-value argument needs only positive grand mean. Uniform averaging of simultaneous translations preserves every bad-entry constraint, and the centered XOR matrix has singular values N times the absolute nonconstant normalized coefficients, plus a zero. For an indicator the nonconstant squared mass is ρ(1−ρ), giving the claimed rank bound. Enumerating both field elements costs O((1+b/ε)²) trials for 0<ε≤1 plus polynomial setup and verification. For a claimed polynomial bound B≥1 choose ε=1/(2B). No matrix search or enumeration of K is charged. Each additional fixed portfolio, polynomial interval and logarithmic hint enumeration multiplies cost by a polynomial. In the program branch enumerate **canonical** A79b paddings or a specified polynomially enumerable family. Arbitrary legal unreachable rows could carry an entire pair, one bit per row using destinations 0 and 1. An exponential choice of such rows is outside this argument. A dense set alone gives no bound here.

For PI-110 the Gram matrix is positive semidefinite by the character eigenvalues and zero **off diagonal** on successful differences. Its product dominates the constant component since all other eigenvalues are nonnegative. The coordinate estimate follows from P00−P0s using exactly N/2 negative characters at nonzero s. The k-distance projection requires 1≤k≤t. Never allow equal letters to separate a pair. With S={0} and uniform nonzero failures in dimension three, ε=1/7 and β=1. Counting equality would admit eight words (0,x) in two coordinates. This refutes that altered convention. The argument is the orthogonal representation method of [Lovász, Theorem 1](https://people.orie.cornell.edu/miketodd/orie6327/lovshannon.pdf). The repository's §572 (`doc/plan/tensor_pv1/572_PARTIAL_COLLECTION.md`) already uses small-bias shifts for coverage, and §14 (`doc/plan/tensor_pv1/14_WPHP.md`) uses a Fourier comparison on auxiliary seeds. Neither argument as used here provides uniform discovery of a low-cost recoding. No implication from P ≠ NP has been proved.

**Next review.** Test X86b after deleting the harmless conjunct. For X86c seek a structural bound on C for an actual verified trial with a uniform seed map. These tests address different premises.

## Finite checks

From atg run the Python fence with assertions enabled. It tests the marking invariant on a finite formula list and the strong product bound on all pairs of uniform nonempty failure supports on two-bit alphabets. It does not verify the unbounded induction or an actual printer.

Expected output is `X86 225`.

```python
from functools import lru_cache
from itertools import product
from fractions import Fraction

def L(x):
    return ('|', x, ('!', x))
U, V = ('&', L('a'), L('b')), ('&', L('c'), L('d'))
H = ('&', U, V)

@lru_cache(None)
def expand(s, a):
    out = {(s, a)}
    if type(a) is tuple:
        if a[0] == '!':
            out |= expand(-s, a[1])
        elif a[0] == ('&' if s == 1 else '|'):
            out |= expand(s, a[1]) | expand(s, a[2])
    return out

@lru_cache(None)
def marked(s, a):
    if (s, a) in {(1, '1'), (-1, '0'), (-1, H)}:
        return True
    if type(a) is str:
        return False
    if a[0] == '!':
        return marked(-s, a[1])
    op, x, y = a
    if s == 1 and op == '&':
        return x == y and type(x) is tuple and x[0] == '|' and x[1] == ('!', x[2])
    if s == -1 and op == '|':
        return False
    E = expand(-s, a)
    return any((-t, b) in E or marked(-t, b) for t, b in E if b != a)

base = ['0', '1', 'a', 'b', U, V, H, L('a'), ('!', H)]
base += [('|', ('!', x), x) for x in base]
for op, x, y in product('&|', base, base):
    a = (op, x, y)
    for s in (1, -1):
        E = expand(s, a)
        bad = any((-t, b) in E or marked(-t, b) for t, b in E)
        assert not bad or marked(-s, a)
        if marked(s, a):
            assert not bad and all(marked(t, b) for t, b in E)
            if len(E) == 1:
                assert not marked(-s, x) or marked(s, y)
assert marked(-1, ('&', 'a', H)) and not marked(1, U)

def beta(mask):
    fail = [d for d in range(4) if mask >> d & 1]
    k = max(abs(sum((-1)**((d & r).bit_count()) for d in fail))
            for r in range(1, 4))
    return Fraction(4*((mask & 1)+k), len(fail)+k)

def clique(adj, available):
    if not available:
        return 0
    v = min(available)
    rest = available - {v}
    return max(clique(adj, rest), 1+clique(adj, rest & adj[v]))

words = set(product(range(4), repeat=2))
checks = 0
for i,j in product(range(1,16), repeat=2):
    adj = {x: {y for y in words if any(u != v and not (m >> (u^v) & 1)
                for u,v,m in zip(x,y,(i,j)))} for x in words}
    assert clique(adj, words) <= beta(i)*beta(j)
    checks += 1
print('X86', checks)
```
