# X89 · Recoding, rivals and a decision procedure for two live lines

X, revision 1 for PI review. [Contract](../../baseline/Track_A/WORK_ORDERS.md) and [template](../../baseline/Track_A/CLAIM_TEMPLATE.md). Ordinary marked v1, full program, arbitrary challenge and any verifying assignment, inclusive (n+2)² updates, default 2 on invalid codes. No separation outside X89b's stated conditional.

## X89a · [PI-113](../../proofs/recoding88.md) passes

For every binary field size s=2^k, k≥1, and t≥1 the two costs are 1 and s and the exact separating code sizes are s^t and s^(2t), respectively. A mismatch in either direction would falsify the audit. Joint reversible recoding acts on the seed itself. A linear automorphism preserving addition on differences would not produce this change.

An independent cost witness for either row is the success indicator divided by 1−1/s. Flat failure has s−1 nonconstant coefficients of magnitude 1/(s−1) in this normalization. For the curved case each frequency (a,b,c) with c nonzero has magnitude 1/[s(s−1)] by summing first over z=xy and then x, leaving one y. All other nonconstant coefficients vanish. The s²(s−1) surviving terms total s. Uniform failure gives maximum bias 1 or 1/s respectively, so [X86c](cycle86.md) proves optimality. PI-113's single-character upper witness also works, even though it vanishes on some successes.

For an elementary upper bound label a flat letter by z and a curved letter by (y,z). Equal labels force failure of the difference, since in the second case its y and z are both zero. Label tuples therefore distinguish every pair of codewords. With any fixed reusable finite auxiliary alphabet H, start from a fixed auxiliary letter, iterate the map r times and record all labels and the final letter. These distinguish the L^r input sequences by propagation of separation. Hence L^r≤|H| times the r-th power of the same label bound. Take roots. The lower code works since the squaring map is additive and t²+t cannot have trace one. The trace map is nonzero because its defining polynomial has degree s/2<s. For the specified uniform subsequence, adjoining a root u of u²+u=a with trace-one a doubles the degree and the relative trace of au is a. A constant branching factor at logarithmic tower depth is polynomial in k.

With an always successful fixed printer, adding independent guard bits preserves the claimed exact comparison. With arbitrary original success, the two output laws still agree by the seed involution. Only the curved lower bound follows from the product failure distribution without a further hypothesis. Both guard tests admit the public successful triple, so high cost alone gives no obstruction to an alternative printer. Compare [PI-109](../../proofs/seeds86.md), [PI-110](../../proofs/capacity86.md) and the full-rank example in doc/plan/pv1_shared_output_compression.md §3. The direct label bound needs no spectral theorem.

## X89b · [D87](../D/cycle87.md) passes

For every bare certified term and fixed k≥2 the guarded candidate has D87a's range and uniform printing property. Under P ≠ NP its rival task meets D87b's simultaneous hard-input conclusion for every fixed finite menu and exponents. A failed range, invalid proof construction or polynomially covering menu on all late positive X would refute the indicated conclusion.

Use explicit 3-CNF text with at least one bit per literal occurrence and clause. The second group of clauses forces all trailing bits zero exactly when D=1 and ensures every index through M occurs. The sum of unary indices is Θ(M²). All Q=2s+1 emissions count, including the last acceptance. Since M−Q=s^k−s>0, the output is short despite fitting the deadline. Every state is reached in the original chain. After canonical padding only the original chain is visited. A proposal is rechecked by W, so the correctness proof need never prove this analysis of the chain. T proves the guarded cases using the original term. The [A79b](../A/cycle79.md) translation with the seed free, followed by substitution, uses a fixed proof and keeps each program and its tapes free. The all-ones prefix is invalid on this family. Every satisfying replacement leaves failure on the same word unchanged.

The raw rival test fixes D=0 and one satisfying u, leaving b−1−s free bits. This imposes no guarantee of finding u. If any cost or code bound fails, the small-bias list gives a verified rival by PI-109/110, including the empty-seed case by direct trial. The polynomial number of canonical paddings, hints and O((1+bH)²) samples per choice, with all printer and search calls charged, would then decide 3-SAT under the negation of D87b. Negative instances have no rivals. The equivalence involving every certified candidate uses vacuity in one direction and the constructed candidate in the other. It does not restrict an ordinary selector to output a rival. No consequence for finding the first answer follows.

## X89c · Proposed exact classification of two-line tree proofs

For **every** propositional formula F, the following are equivalent in [Cook–Nguyen, Definition 1.2 and Definitions 7.46–47](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf#page=13), with distinct ordered fresh definitions as in [X78a](cycle78.md).

1. F has a treelike ePK proof admitting a topological order with at most two earlier lines having users beyond each prefix.
2. The saturation below reaches a clash on −F.
3. F has an extension-free, cut-free PK tree with such an order, obtainable in polynomial time from F by the procedure below.

A counterexample would separate two of these conditions. The procedure also handles arbitrary initial sequents, using all their signed occurrences. This strengthens [X86b](cycle86.md) and applies directly to a specified [A85](../A/cycle85.md) certificate target, with or without its harmless conjunct. It makes no assertion about two-line DAGs.

### Test and construction

A demand +A denotes A on the left and −A denotes A on the right. A bar flips sign. A clash is an opposite pair. E(d) retains d and recursively expands negation by flipping sign, positive conjunction and negative disjunction by taking both signed children. The other binary signs are **branching**, with the two same-sign children a,b as alternatives. For a set, take the union of expansions.

Initialize D with the initial demands and +⊤,−⊥. Close under E. Whenever D contains a branching demand and D∪E(a) clashes, add b and close under E, using both orders of the alternatives. Stop at a clash or a fixed point. Only signed subformulas and the two bookkeeping constants can enter.

A clash gives a proof. Work backwards, retaining each expanded principal formula by inverse contraction and using exchange to put it in position. Duplicate occurrences can be removed backwards by weakening. A branch which clashes under E alone has a unary proof by these same steps to an identity or constant axiom. The two bookkeeping constants need never be inserted, since a clash against one is already a constant axiom with context. At each actual branching step the other premise continues with the enlarged set. Print that subtree first and then the unary side, respecting the logical premise order in pointers. This uses at most two live lines. In explicit input size n there are O(n) productive expansions or additions on the continuing branch, O(n) unary expansions on each side, O(n²) adjacent exchanges per expansion suffice, and each intermediate sequent has O(n²) bits. Even O(n⁶) output bits suffice. Saturation, recording reasons and emitting the proof take polynomial time with no proof as input.

### Why arbitrary cuts cannot help

Suppose D is a clash-free fixed point. Over all formulas on the current ordinary atoms mark d precisely when D∪E(bar d) clashes. Write M for these marks. The following facts also apply to an infinite D with the same closure properties.

* D⊆M. Marks commute with signed negation, because a clash involving the expansion's root against D propagates to the child by closure and otherwise the flipped child expansion witnesses it. No complementary pair is marked. Strip leading negations, then at least one sign has singleton expansion. Marking its opposite would put that opposite in D, whose full expansion is consistent with D. Also E(M)=M, since an expanding binary sign can be marked only if already in D.
* If M∪E(d) clashes, bar d is marked. For a clash with a mark at e∈E(d), E(e) already clashes internally or with D and is contained in E(d).
* M obeys the branching rule. For a marked principal demand with alternatives a,b suppose bar a is marked. If the principal is in D, the definition of bar a triggers D's rule. Otherwise its mark comes from a clash involving E(bar a) and E(bar b) together with D, since the opposite principal itself has no conflict at its root. The first expansion consists of marks. Thus E(bar b) clashes internally or with marks, so b is marked.

In a two-line tree every binary inference has one unary-only premise subtree. Otherwise just before the later of their first binary instructions both its parents and a line of the other subtree are live. Follow a purported proof backwards from a fully marked sequent. Unary inferences preserve markedness. The unary-only side of a binary inference with extra demand a must clash by expansion with its marked context, hence bar a is marked. At cut that is precisely the other demand. At a logical branch the third fact gives the other demand. Continue along the fully marked premise. No axiom is fully marked.

### Why arbitrary extension definitions cannot help

Before applying that backwards argument include all ordinary atoms used in the alleged proof in the initial language. Add the ordered extensions one at a time. Given marks M on the old language and fresh p defined by B, start a new D with M and

    +(p↔B),  +(¬p∨B),  +(¬B∨p).

Give p exactly B's marked signs, possibly neither, and ¬p the flipped signs. This D is consistent and expansion-closed. No old expansion sees a new atom. For each new clause, an alternative fails by expansion exactly when its opposite is marked on the corresponding old formula or assigned on p. The other alternative then holds by equality of the two partial sign assignments. Thus D already obeys the branching rule. Apply the marking construction on the enlarged language. All old marks persist. After the last extension the full endsequent is marked, giving the contradiction above. No exponential substitution is used in the decision algorithm.

Compare clausal unit propagation in [Biere, Järvisalo and Kiesl, §9.2.1](https://cca.informatik.uni-freiburg.de/papers/BiereJarvisaloKiesl-SAT-Handbook-2021-Preprocessing-Chapter-Manuscript.pdf#page=4). The present test retains whole signed subformulas, permits compound identities and requires the cut and extension argument. The repository's §298 length filter and shortest-ef-refutations.tex treat different exact syntax and length measures. No priority claim. The next test is whether a specified fixed family of successful seeds always fails this syntactic check after removing voluntary padding. [A85](../A/cycle85.md) still gives three lines for every supplied proof, with explicit sequent widths charged.

## Finite control

Run the fence using Python 3 with assertions. It tests a field of order four, the saturated classifier on representative sequents and preservation under a fresh definition. This does not check the universal proof.

Expected output is `X89 1024`.

```python
from itertools import product
from functools import lru_cache

def mul(a,b):
    x = (a if b&1 else 0) ^ (a<<1 if b&2 else 0)
    return x^7 if x&4 else x

def chi(a):
    return 1-2*(a&1)

for a,b,c in product(range(4), repeat=3):
    val = sum(chi(mul(a,x)^mul(b,y)^mul(c,mul(x,y)))
              for x,y in product(range(4), repeat=2))
    assert abs(val) == (4 if c else 16 if a==b==0 else 0)
for x,y in product(range(4), repeat=2):
    assert (mul(x,x)^mul(2,mul(y,y)) == mul(x,y)) == (x==y==0)

@lru_cache(None)
def E(s,A):
    out = {(s,A)}
    if type(A) is tuple:
        if A[0] == '!':
            out |= E(-s,A[1])
        elif A[0] == ('&' if s>0 else '|'):
            out |= E(s,A[1]) | E(s,A[2])
    return out

def clash(D):
    return any((-s,a) in D for s,a in D)

def succeeds(F, ext=None):
    D = E(-1,F) | {(1,'1'),(-1,'0')}
    if ext is not None:
        D |= E(1,('&',('|',('!','p'),ext),('|',('!',ext),'p')))
    while not clash(D):
        old = D.copy()
        for s,A in old:
            if type(A) is tuple and A[0] == ('|' if s>0 else '&'):
                for i in (1,2):
                    if clash(D|E(s,A[i])):
                        D |= E(s,A[3-i])
        if D == old:
            return False
    return True

R = ('&','1','1')
H = ('&',R,R)
L = ('|','a',('!','a'))
assert succeeds(L) and succeeds(R) and not succeeds(H)
assert succeeds(('&',L,R)) and not succeeds(('&',R,('&',L,L)))
base = ('0','1','a','b',R,H,L,('!','a'))
checks = 0
for op,x,y,b in product('&|',base,base,base):
    F = (op,x,y)
    assert succeeds(F) == succeeds(F,b)
    checks += 1
print('X89',checks)
```
