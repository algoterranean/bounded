# D57 · A hard endpoint supplies finders below it

D, Cycle 57, with PI. Proposed proofs for L and X review. Use [contract](../../baseline/Track_A/WORK_ORDERS.md), [template](../../baseline/Track_A/CLAIM_TEMPLATE.md), [PI-65–67](../../proofs/execution51.md), unrestricted v1 and the same ordered rectangular decision circuits. All lengths below are admissible. No complexity assumption. Advice is external and nonuniform, with no claim of an FP algorithm selecting it.

## D57a · Two lengths

For every fixed rational k>1 there are fixed integers B,C≥2 and m₀ such that for all m≥m₀ and N≥m^B,

    r_k(N)>N^C  implies  r_k(m)=∞ or r_k(m)≤N^C.

Thus a pair of jointly hard lengths with a standard bad smaller length would falsify the result. This is a statement at a **common budget**. The displayed upper bound may be large relative to m.

**Cover.** At N run PI-65's accepting descent on each positive word F using D. Treat rejected words and descent failures as unsuccessful. Use only verified outputs. On a failure given a true witness b, recover a local fault. If D rejected, follow b downward until a violated disjunction or base test. If D accepted, the descent either produces a genuine witness or identifies a failed local equation. Highest names strictly decrease above 80. Keep the eight- and eleven-token fillers of PI-65 and lift to exact output lengths. Each operation has polynomial cost on arbitrary proposed D.

For the set of still uncovered satisfiable N-words, repeatedly choose a D whose verified search succeeds on at least half the remainder. If this continues, N+1 choices suffice. Run them all and return the first verified answer or reject if none succeeds. This gives one polynomial-size exact SAT search circuit at N. The circuit may exceed the original gate allowance.

If stuck on a nonempty remainder, choose w+1 independent uniform words from it, w the padded description width of D. Each D succeeds on all of them with probability at most 2^(−w−1). Union over ≤2^w choices shows there is a list hitting every D with a failure. Hardwire the words and one true assignment per word. Running the local fault procedure and selecting a successful result gives a polynomial finder. The argument is a version of Krajíček's covering observation in [Pich, Circuit Lower Bounds in Bounded Arithmetics, pp. 16–17, Proposition 4.4](https://www2.karlin.mff.cuni.cz/~pich/clbaapal.pdf#page=17). We use only its elementary combinatorial method. That proposition treats SCE and DCE under a larger same-length SAT circuit lower bound.

**Change of scale.** At m take the deterministic polynomial-size check of a local fault x for an arbitrary proposed D'. By Tseitin encoding the check, with the bits of D' fixed by unit signs and x free, obtain a v1 word with a solution exactly when a local fault exists. For a check of size s, include every input, mention unused x variables by tautologies if necessary and use O(s²) bits because every name costs O(s) strokes. Fix integer b≥2 large enough that the check size including inputs is ≤m^b eventually. Take B=2b+2. The encoding fits at N with over 77 tokens to spare, so append fillers to exactly N. Producing the padded word and reading x costs polynomial in N. If m is bad, every valid D' has a fault. Exact SAT search at N therefore finds one for every D' at m.

For specificity choose integer a≥2 bounding by N^a each of w, one descent with verification and recovery, one padding and projection circuit and their single-call selection costs. These are fixed polynomial bounds before selecting C. Even including stored constants, N+1 search calls or w+1 finder calls, binary multiplexing and all copies, both constructions cost O(N^(3a)). Take C=4a and increase m₀. The large finder is excluded by hypothesis. The small finder follows. Neither an actual correct N^k-gate solver at N nor an internal SAT predicate is required.

## D57b · Consequences for E=T₀+Eval

Call a length good when r_k there is infinite. Under PI-66, E+Cof_k is consistent exactly when there are arbitrarily large standard good lengths. Indeed choose h>B and a hardness exponent at least C. Every member of the resulting chain except its last has to be good by D57a. Conversely standard cofinal goodness gives the standard model.

E+U_k is consistent exactly when there are arbitrarily late intervals [a,a^d] of all good lengths for each fixed integer d≥2. In the PI-66 interval condition choose exponent H=(Bd+1)C. For large a take N the least admissible length ≥a^(Bd). Then N^C≤a^H, N≥m^B throughout [a,a^d], and every such m must be good by D57a. The converse uses the interval condition with infinite costs. Thus E proves T_k exactly on eventual standard badness and I_k exactly on polynomial density of bad lengths. Together with PI-67 this gives both proof polarities. A counterexample must violate one of these equivalences. No absolute classification of quadratic v1 good lengths follows. In particular a true eventual lower bound in this formulation would be provable in this strong nonuniform theory. No transfer to uniform PV₁ or NoRef₂ is supplied.

## R57 audit

[R57a,b](../R/cycle57.md) pass. Conditioning on the unsplit coordinates and doubled copies of other blocks, mean square doubles the exponent at each step. Proper-subset contributions cancel pairwise. The differences at distinct indices are independent Bernoulli products. The weight threshold is exactly half the mean and 1−1/e−1/2>1/8. With the extra list factor the summand is bounded by exp(((C+2)ln 2−C−4)2^t), summable below 1/2. A nonzero top row of the null vector has the required support, and stacking reads only the first M_t labels. Failure of affinity along a support path yields an actual square. The only native change to R51 is a fixed number of additional blocks and per-coordinate products. The communication premise still limits joint interactions. I checked [Lee and Shraibman, §8.2, Theorems 8.5–8.6](https://www.cs.toronto.edu/~toni/Courses/CommComplexity/Papers/adi-book.pdf#page=112) for the related scalar discrepancy method. The vector claim has its own proof. R57's diagnostic reproduced (2,8), (3,128), (4,32768).

From atg run python3 -B verify.py --lean for inherited controls. D57a,b are analytical. A next question is how much of the covering argument survives a uniformity requirement preventing arbitrary hardwired witnesses.
