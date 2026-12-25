# PI-110 · A tensor bound on joint success codes

PI and X, Cycle 86. Use the successful trial sets of [PI-109](seeds86.md). A code in V₁ × … × V_t separates every pair of distinct words if their XOR in **some** coordinate i is in S_i and nonzero. Allow different checks and widths and arbitrary joint nonuniform code design. This is independence in a strong product of failure graphs. Each graph joins distinct words with unsuccessful difference.

For each coordinate take any ε_i-biased distribution supported on failures, including the explicit list if every sample fails. Let P average XOR shifts in that coordinate. Write

    β_i=N_i(P[0,0]+ε_i)/(1+ε_i).

Every such code has size ≤ product_i β_i. For nonempty S_i, β_i≤2N_i ε_i/(1+ε_i). For proof use the real symmetric Gram matrix

    B_i=(P+ε_i I)/(P[0,0]+ε_i).

The denominator is positive since zero bias forces uniformity. Characters make B_i positive semidefinite with unit diagonal. Entries vanish on nonzero successful differences. On constants its eigenvalue is N_i/β_i. The tensor product dominates J/(product_i β_i) in positive-semidefinite order by the product eigenbasis. Its restriction to a separating code is the identity. Evaluate on the code's all-ones vector. For any s in S_i, P[0,s]=0. For s≠0, P[0,0]−P[0,s] is twice the sum of eigenvalues indexed by characters negative at s divided by N_i, at most ε_i. For s=0 the inequality is immediate. Empty success permits one codeword even at zero bias. For a minimum of k separating coordinates project to any t−k+1 coordinates, retaining injectivity and separation.

### Reusable side resources

In the identical-factor case allow a fixed nonempty finite auxiliary alphabet H with symmetric irreflexive separation relation. A map from [L] × H to V^t × H must carry separated pairs to separated pairs using OR, with distinct values separated on [L]. Then L≤β^t. Concatenate r copies by feeding the returned H value to the next map with a new input symbol. A first disagreement forces either permanent separation in recorded V outputs or separated auxiliary states which propagate. From a fixed initial state the L^r outputs separate. Partition by final state and get L^r≤|H|β^(tr). Take r-th roots and let r increase. This allows any fixed finite auxiliary system. A growing external supply would require a separate argument. Compare the exact repeated catalyst of [PI-2](rigidity.md). These are different categories of maps.

### Application

Repeat PI-109 with ε=(Q+2)^(-a)/4 in each trial. Failure on all tested seeds in a common window forces every nonempty success set to have β/N≤(Q+2)^(-a). This holds simultaneously for every product and all repeatable conversions above. Conversely suppose one trial on each sufficiently late window has a code of length t≥1 with size strictly greater than max(1,(N/(Q+2)^a)^t), or such a conversion with L above this bound. Its successful set is nonempty, so the explicit trial list must hit. This yields a deterministic certificate printer or actual refuter, according to the application. For the latter require coverage of each valid input via its own paddings. No code or tensor power need be computed.

A falsifier is a code or a repeatable conversion above the bound with no sample success. Compare [Lovász, Theorems 1 and 9](https://people.orie.cornell.edu/miketodd/cornellonly/or637/lovshannon.pdf#page=5) on Shannon capacity and eigenvalues. The PSD method is classical. This application imposes no separated inputs on a general proof. It does not imply nonproof. See the edition 17 controls.
