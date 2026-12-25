# X25 · Criticality on a fresh raw bank and stability of sparse prescriptions

X, revision 1. Independent audit of the PI's proposed extension of [L24](../L/cycle24.md) and [X24](cycle24.md). Under the construction specified here the proof passes. The language, raw machine and inclusive verification clock are unchanged from [L22](../L/cycle22.md). This is an analytical proof, with no claim of a compiled transition certificate.

## Statement under review

For every fixed rational 0<β<2, T₀ and hence V⁰ do not prove

    ∀E ∃Y [Good(Y) ∧ n(Y)≤⌊m^β⌋ ∧ ∀Z ¬Succ(E,Y,Z)].

The formula uses the exact marked encoding, n is serialized formula length, m is actual program length, and the universal trace test uses all strings or the canonical polynomial ceiling of L22. A falsifier would be a proof of this assertion at an allowed β. There is no need to posit P ≠ NP and no inference that the capped assertion is true. In particular no uncapped result, ordinary universal FP nonproof or PV₁ nonproof is obtained.

By [X24's finite-dialogue compactness proof](cycle24.md) it suffices for every fixed J and every J-term shallow strategy A_i(E,Z₁,…,Z_{i−1}) to produce arbitrarily large actual E on which every eligible attempt has a real canonical successful trace by its stage. Return a fixed default for ineligible attempts. Interpret every G occurrence with the same reply on identical inputs on the final table. Arbitrary predicates unavailable as gates in term operations must remain so. The rest of this audit proves the finite assertion.

## Scale choices and code

Write N=⌊m^β⌋, σ=1−β/2>0, w=⌊log₂ q⌋. Fix 0<a<σ/10 and 0<δ<a/20, and let

    H=⌊q^a⌋,  W=largest power of two ≤q^(1−2a),  k=⌊log* W⌋,
    p=q^(−δ),  g=⌈q^(2δ)⌉,  D=⌈2/a⌉.

One can further choose a<β/2 to ensure H<N. Rounding does not affect the estimates. In particular √N=q^(1−σ+o(1)). All geometric choices are public, fixed by size and the finite fragment before any sampled logical data.

* Through h=⌊w/4⌋ use the exact trie. On h<n≤H use L24's full short records with O_J(H) one-bit permutation slots of width W, J fixed. They take q^(1−a+o(1)) states including copies, scans and emission states. For each stage j, the target short record is active exactly for its eligible short attempt. Empty inactive entries are written too.
* On H<n≤N take the least dyadic t≥√n. For each stage j and scale t allocate an independent raw bank of M=⌊q^(1−3a)⌋ one-bit coordinates. There are O_J(w) banks, using o(q) states even with alignment, distinct subtrees and a fixed multiplicity of return phases per scale. Each raw bit is a legal transition choice. A full binary address tree with a terminal bit read takes O(M) states and O(w) transitions per lookup. No tree copies indexed by each represented output bit, arithmetic address or current formula coordinate are permitted or needed. Use an independent permutation slot per bit of each stage-scale header encoding a chunk number and D shifts. This adds O_J(w²) slots. Implement the h-trie and H cutoff before any arithmetic setup. Above H use O(w)-bit binary counters and choose or reject the scale by polynomial-in-w sweeps per input bit. Invalid formulas are irrelevant to the successful attempts.
* Put b_t=⌈log₂(t²+1)⌉. At a given stage use the [X24 construction](cycle24.md) of L_t=2t b_t output bits representing 2t positive-index fields, including the selected alignment samples. In all inactive scales specify a zero target. A valid target has exactly the desired ones at named variables and zeros at unnamed ones. All target maps, including activation, are AC⁰ by position and token enumeration. In particular no AC⁰ ranking or sorting of a variable-size support is required.

Split each M-bit raw bank into ⌊M/(D L_t g)⌋ chunks of D boards, each board L_t parity groups of g bits. Unused tails are ignored. A header chooses one chunk and D cyclic shifts modulo L_t. To read logical bit x, take the XOR of the parities in the D groups addressed by x plus the respective shifts. Invalid headers have fixed defaults. A given output position has one distinct group on each board, and two different output positions never share a group. The number of chunks per bank is at least

    q^(σ−3a−2δ−o(1)) ≫ q^a.

On the long arm test the stages in order. As in X24 construct n draft positions, comparing every field to a binary counter, advancing the input head once per draft position. Verify in fixed token phases, compensating return moves, and emit only through the marked maximum index. At most one stage emits. The machine need not know which earlier attempt targeted which scale. Earlier boards may encode arbitrary data at a given scale, so verification before emission matters. Header and address loops can use fixed-width sweeps and fixed-duration arithmetic independent of payloads. Reading a group on the fixed tape layout uses O(g poly(w)) steps even if its address is formed anew for each raw bit. Use the tape-A scratch strip beside the draft-index counter, with the draft on B left untouched between emissions of draft bits. Short and long verification use X24's order. The long cost is

    O_J(n L_t D g poly(w) + n poly(w)) = o(n²),

since g/√H≤q^(2δ−a/2+o(1)). Work counters and directory entries fit O(w) bits per value. The h-trie and the O_J(n(k+1)) short arm meet their separate deadlines. Thus the inclusive (n+2)² budget holds eventually at every eligible length. The raw and one-hot serialization is polynomial-size constant-depth.

## Logical data and the invariant for synthetic traces

For each stage choose independent original PMM data, independent uniform raw bits u_j and a mask of independent p-stars for each original raw position. The mask is external to the physical code and used only to describe the existence proof. Restricting to the mask means fixing all nonstars to their original bits, leaving stars free. The original star values serve as the actual initial filling.

A stage's sparse prescription records the values to write at its own PMM endpoints, and, for each scale, the chosen chunk and shifts and at most one raw flip per output bit. A flip can be specified by board and within-group ordinal, with a no-flip flag. Give inactive scales and any failed installation fixed safe no-flip defaults. Thus for every setting of the still-variable later stages, even off the success path, there is at most one flip per parity group. Prescription lengths are O_J(√N poly(w)) because the L_t sum is O(√N w). All changes within an installed stage refer to its own **original** data.

After the original data and masks of stages <j are hardwired, the installed earlier stages and their prescriptions are AC⁰ functions of the original variables of stages ≥j. This statement is inductive and uses the conditional encoder below. The installed physical values themselves are not conditioned on. A synthetic trace for Y_i with i<j simulates through at most stage i. On provisional admissible inputs it returns the actual successful trace when one has occurred by i, and default otherwise. This is AC⁰ in the future variables and Y_i for three reasons.

1. All queried permutation matrices are fixed, so every chain path and endpoint is a constant. Its payload can still vary shallowly. Short successful traces use [L24](../L/cycle24.md).
2. Earlier raw base bits are fixed. At most one bit per parity group varies from that base. At any prefix of a group its XOR is the public prefix parity toggled if and only if a flip occurred within that prefix. This last test uses an OR, even if the location varies. Intermediate accumulators involve at most D groups. A fixed set of headers or addresses has only polynomially many possible values, so all pointer and arithmetic trace fields follow by parallel enumeration. The assignment comparison uses running AND of agreement and OR of earlier matches. Verification and emission use the compensated token timing in X24. Keep arithmetic loop lengths independent of data or indexed by the enumerated size and header values. Check the frozen tail and canonical tableau size as in L22.
3. Truncated replies never need success or continuation at stage j. In particular no unknown current PMM endpoint or arbitrary current raw parity is used to produce the Y_j target. Fixed J compositions, including recomputation of earlier assignments, have bounded depth. A synthetic reply is allowed a default if a provisional query is ineligible or unsuccessful by its stage.

## The current long installation

Condition on all original data except u_j and its mask. The PMM matrices of stage j may be fixed for this step only. Compute the vector B comprising all earlier sparse prescriptions and the complete desired records and activation bits for attempts through j, using the synthetic prior replies. This is a fixed-depth polynomial-size function of u_j. The masks of stage j have not entered any earlier prescription. Thus p-restriction criticality applies without a selection bias.

For a circuit of polynomial size and fixed depth, [criticality, Theorem 1](https://williamhoza.com/teaching/autumn2024-circuit-complexity/switching-lemma.pdf#page=1) bounds failure of depth ≤T by at most (p poly(w))^T. Choose a **constant** T large relative to 1/δ and the polynomial exponent for the number of outputs. The chance any restricted B-bit has depth exceeding T is o(1). Every group has a star except with probability O_J(q w exp(−pg))=o(1). These bounds are over the original product law, with no conditioning on preceding success. If the circuit parameters at stage j depend on earlier T values, choose the constants successively over the fixed J stages. There is no backward dependence since B is determined before the current encoder.

The following conditional support detector is itself AC⁰ in all still-variable data with the current mask and base hardwired. For each B-bit and each star, test all fillings of weight ≤2T and their one-coordinate neighbors for a change. Whenever depth is ≤T this identifies all relevant variables. Indeed two strings differing only at the star and giving different results follow two paths of total size ≤2T. Replace their common bits outside those paths by zero. The two values persist with weight ≤2T. Each tree uses at most 2^T−1 distinct variables. The union of marked stars is at most

    O_J(2^T √N poly(w)) = q^(1−σ+o(1)).

A detector using only one-bit changes at the actual raw word would be inadequate. The mask and the test fillings are independent of values of the future variables. All enumerations are polynomial at fixed T.

Spoil every group containing a marked star. At each scale some chunk has at most L_t q^(−a) spoiled groups summed over D boards. Indeed the number of chunks times this threshold is of order M q^(−a)/(Dg)=q^(1−4a−2δ+o(1)), strictly larger than the global number of spoiled groups. Within such a chunk, D independent shifts fail to give a clean group to a given output position with probability ≤q^(−aD). Sum over L_t≤q^(1−σ+o(1)) positions to obtain a tuple good for all positions. No approximate counting is needed. Enumerate all chunk and shift tuples, check the clean-hit condition and use the first successful tuple. There are polynomially many since D is fixed.

For each output bit, take its first designated clean group with a star. If the base XOR disagrees with the target, flip the first star in that group. Base parities and first stars are constants once the current data have been hardwired. Distinct positions use disjoint groups. Thus the encoder is AC⁰ in the future variables, including the current PMM data with its unknown endpoint. A no-solution fallback flips nothing. On the good restriction, unchanged relevant coordinates ensure B is unchanged after reevaluating the earlier prescriptions and the dialogue at the modified raw stage. Consequently every earlier physical overwrite stays fixed, and all desired targets through j still agree with their pre-installation values. This works even if the query strings themselves vary.

## The current PMM installation

Now hardwire original raw u_j and its mask, and all other stages' original data. Let D_j denote the earlier recursive prescriptions and the current raw prescription and PMM target values computed before endpoint edits. Monitor D_j as functions of the original current PMM variables. Include the target tuple recomputed at the table with the raw changes and the partial current PMM edits applied. Here one can evaluate synthetic earlier replies from the physical table formed by D_j, without rerunning the installer on modified PMM bits. The current target record remains the pre-edit one. No current trace is needed.

Fix a deterministic order of current PMM slots. At one step hardwire the other current slots, including all previously edited endpoint addresses but always only their original payloads, recomputing earlier overwrite values as functions of D_j. The monitored vector is AC⁰ in the current slot. List the original payload coordinates whose flip changes D_j or the recomputed target tuple. If an actual overwrite changes the target tuple then its endpoint belongs to this list. When D_j is preserved, the earlier physical overwrites, the current raw modification and the PMM overwrite values are preserved, so the virtual flip in the recomputation has exactly the actual effect. If D_j changes the location is listed directly. This use of virtual flips does not require that applying the physical edit also reruns the installer. No conditioning on prior success or on the truth of any detector test occurs.

There are O_J(√N poly(w)) monitored bits. Even including all raw bits of the selected chunks gives O_J(√N g poly(w)). The [X14](cycle14.md) sensitivity and PMM relabeling estimate bounds the changing probability per slot by O_J(√N g poly(w)/W), since the expected list length is polynomially smaller than W. See [Rossman's full permutation extension after Theorem 1.6](https://eccc.weizmann.ac.il/report/2024/107/download/#page=6). The number of slots is O_J(H+w²). Summation costs

    q^(−σ+3a+2δ+o(1)) = o(1).

Averaging the slot order is unnecessary in this parameter regime. Counting all raw bank bits as monitored bits would be too expensive. Only sparse changes or the chosen chunks are needed.

## Conclusion and review limits

Over the original product data and masks the probability of any bad installation is o(1) by union over fixed J, using the two separate conditional analyses above. At each successful stage all earlier target values are preserved. Every current eligible attempt is answered by its own installed record or a verified earlier success. On the final table, successive true replies coincide inductively with the truncated synthetic ones. This proves the required finite fragment and hence the negative-only nonproof at each strict subquadratic cap.

Checks are analytical, using the earlier finite execution controls. A new verification priority is a fully timed implementation of the public arithmetic and one-variable parity traces, including all malformed-header defaults and slot copies. With β=2 the choice a<σ/10 is unavailable. No statement here removes this length limitation.
