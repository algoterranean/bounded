# G3188 — odd-prime field-valued branch-free full IPS, actual native F3 packet

**Result.** For fixed prime p≥3, actual n×n×n tensor over Fp with paid rank budget k=n+c, given invertible Fp third-slice combo A and second combo B satisfying rank_Fp((A^-1 B)^p−A^-1 B)>(2p−1)c, admit uniformly polynomial-size full IPS certificate for original factor-coordinate system with actual field equations X_j^p−X_j. Polynomial exponent independent of c (p fixed). Native actual F3 implementation below, separate field-valued packet and point verifier, NOT old GF2/Boolean codec. General p algebra theorem exact; native p=3 only. No claim arbitrary rank instance or arbitrary proof synthesis, no ordinary P vs NP independence, BRCP/PaidEscape/unary D/public push. Parent ROOT3191 supplies separate explicit odd-characteristic rank and sparse lower-bound results; this compiler concerns full proof certificate and deterministic translation of actual rank detector.

## 1. Exact formal rank correction over fraction field

Symbolic actual CP factor arrays U n×k, V k×n, D=diag(t_l), E=diag(z_l), t,z the selected third-mode Fp-linear combinations. Let

    Ã=U D V, B̃=U E V, δ=det Ã, W=V adj(Ã) U,
    R=W/δ, Q=I−D R, Q'=I−R D.

Work for proof only over fraction field of Fp[X]. δ nonzero polynomial: A combo nonzero so each t_l can be specialized to1 in first n terms, U,V chosen to yield identity. Thus RDR=R, DR and RD rank n projectors, Q,Q' rank c (as G3180). Identity in associative ring:

    R−D^{p−2}=Q'(I−D^{p−1})R−D^{p−2}Q+R(D−D^p)R.

Expand RHS and cancel. Hence R*=R−R(D−D^p)R differs from D^{p−2} by rank≤2c. For p fixed, telescope p−1 products to see E(R*E)^{p−1}−E^p D^m rank≤2(p−1)c, m=(p−2)(p−1); diagonal D,E commute. Let K(D)=Σ_{j=0}^{p−4} D^{p−2+j(p−1)} (empty for p3), so D^m−D^{p−1}=K(D)(D^p−D). Then

    E^p D^m−E = E(D^{p−1}−I)+(E^p−E)D^m+E K(D)(D^p−D).
    E(D^{p−1}−I)=−E Q'(I−D^{p−1})+E R(D^p−D).

The latter follows I−D^{p−1}=Q'(I−D^{p−1})+R(D−D^p). Thus subtract the three diagonal field-error corrections from E(R*E)^{p−1}−E; remaining rank≤2(p−1)c+c=(2p−1)c. No t,z field membership assumed until corrections; identities formal. Since third combinations have coefficients in Fp, t^p−t and z^p−z are exactly the same linear combinations of original field errors, by Frobenius (a^p=a for scalar coefficients). No Boolean x²−x substituted for odd-field variable constraints.

Clear denominators BEFORE actual circuit. Write D_Z,E_Z diagonal corresponding linear combinations of actual original Z field placeholders, N0=2(p−1), and S=δ W+W D_Z W. At actual Z, S/δ²=R*. Define

    J = U [ E(S E)^{p−1} − δ^{N0} E
            − δ^{N0} E_Z D^m − δ^{N0} E K(D) D_Z
            − δ^{N0−1} E W D_Z ] V.

At actual Z, J/δ^{N0} is corrected rank-bounded expression, so all ((2p−1)c+1)-minors vanish in fraction field, hence identically formal polynomial via injective embedding. At Z=0, S=δW and

    J0= δ^{p−1} B̃(adj(Ã) B̃)^{p−1} − δ^{N0} B̃.

Actual residual convention Y=T−CP. Form A'=Ã+Y_A, B'=B̃+Y_B from same actual coefficient vectors; at Y actual, these equal supplied A,B, determinant δ'∈Fp* and δ'^{N0}=1. Then shifted J0(A',B') evaluates to B(A^-1 B)^{p−1}−B = A[(A^-1 B)^p−A^-1 B], a matrix with rank exceeding (2p−1)c. Deterministically select actual nonzero r×r minor r=(2p−1)c+1≤n, compute its nonzero determinant v and scalar inverse v^-1 in Fp. Define full IPS circuit

    C(X,Y,Z)=v^-1 (det shifted_minor − det J_minor).

At zero Y,Z both determinant polynomials identical, C=0. At actual Y,Z shifted determinant=v, corrected determinant=0 formal, hence C=1. Division only by fixed nonzero scalar v in actual ground field; no symbolic division, no inverse variable matrices or hidden PIT. Deterministic FP for fixed p, using actual determinant and CP factor circuits polynomial in paid n,k; syntactic degree O(n²) for fixed p and selected minor order, field-degree guard logarithmic. Fraction-field arguments are external formal proof, not computational steps.

For p3 in native compiler K(D)=0, m=2, N0=4:

    S=δW+W D_Z W,
    J=U[E(S E)^2−δ^4 E−δ^4 E_Z D²−δ³ E W D_Z]V.

Use original U,V factor order, coefficient vectors avec/bvec (every F3 trit), actual numeric B A^-1 B A^-1 B−B rank guard (δ^4=1), no normalization needed. Adj(A) computed via actual monic Berkowitz charpoly sign-correct odd prime recurrence, Horner adj(A)=(-1)^(n−1)(A^{n−1}+c1 A^{n−2}+...+c_{n−1}I). Classical Cayley–Hamilton proves identity over generic invertible matrix and specialization, division-free. Gate cost O(n^4)+fixed-p matrix products, k≤about n(1+1/(2p−1)) on detector; degree grows polynomial even when c grows. No enumeration of t branches.

## 2. Literal actual F3 proof codec and point relation

fieldips3188.py and compiler3188.py separate native packet, actual field-valued instance. T dense row-major, each F3 value encoded two bits (little endian, 3 rejected), final true marker. Unary marked k (k ones plus final true). Slice combinations each n trits, marked. Shape checked n≥1 and exactly n³ entries before loops. Fixed F3 gate grammar constants 0/1/2, input, add, multiply; negation multiply by2. Count gates in gamma-coded natural (gamma of n+1), gate op tag + required gate index args, all references strictly earlier, input indices <2(3nk)+n³. Original lane order X factors, Y coordinate errors T−CP, Z field errors X³−X. Last gate sole output. Then gamma field degree m, exact 2(m+1) trit bits monic F3 irreducible polynomial, final true marker. Decoder rejects malformed/truncated/range, excessive count before looping. Degree recurrence checks actual syntax; require 3^m>8 max(1,3*syntactic degree). Field modulus actual irreducibility via Rabin (Frobenius iterates mod f, gcd for each prime divisor of m, final equality); factoring m trial division polynomial in actually paid m. Not brute-force irreducibility check in verifier. Generator may exhaust monic trit polynomials because m=O(log n) on its own proof; no claim that general arbitrary large modulus generation polynomial.

Actual field arithmetic uses base3 polynomial coefficients, F3[X]/f operations, actual test point field coordinates each m encoded trits (2m physical bits), final marker. Exact evaluation gives both identities at that point. Proof predicate syntax+all legal extension points is actual FP-open evaluator plus bounded universal quantification, matching prior model/witnessing setup but over F3 native grammar. Degree guard implies formal identities from all-point equality by Schwartz–Zippel over finite field (degree after substitution ≤3 syntactic degree). Native test relation never claims deterministic full PIT. Actual compiler returns complete accepted packet via algebra above. APIs:
- compiler3188.compile_ips(T,n,k,avec,bvec,meta=None) paid numeric helper.
- compiler3188.compile_paid(Twire,n,Kwire,Awire,Bwire) actual trit/unary marked checker+generator.
- fieldips3188.syntax_paid(Twire,n,Kwire,pkt), evalids_paid(Twire,n,Kwire,pkt,point).
No claim GF2 codec compatibility. I/O packet/evaluation algorithms FP using paid gate, degree/field, and point widths; actual proof search outside detector unaddressed. U may prove full certificate completeness on actual compiler guard via true universal-open syntax and pointwise evaluator correctness; parent's separate family gives stronger separation.

## 3. Native actual controls

Two F3 binary-sized field-valued families. Small original F9 multiplication tensor slices I and [[0,2],[1,0]], n=k=2, detector rank(B³−B)=2>0, actual F9 eigenvector decomposition CP witness. Larger n6,k7: direct block three F9 multiplication tensors plus one genuine nonzero F3 rank-one summand whose third vector e0−e2 annihilates both supplied combinations (A selects first coordinate each pair, B second). A=I, B block companion; rank(B³−B)=6>5. Actual F9 supplied seven terms, all nonzero, actual coordinate zero, some field errors nonzero. No claim exact extension rank/identifiability of second fixture. Parent's exact near-minimal growing-defect family separate. Both actual packet syntax/identity points and GF9 common-zero field lane correction pass; test physical marked trit packet and malformed 3 trit/missing marker, field modulus direct quadratic check. General odd-prime proof not native for p>3; actual F3 packet/compiler fully tested as specified.

## Verification

Pinned Lean4.26 five new principal checks (0 axiom-free, ordinary propext only, no sorryAx): exact p3 reflexive inverse correction as noncommutative ring identity (assumption RDR=R redundant after algebraic cancellation), product telescoping, commuting diagonal product, field diagonal correction with leftover Q', final scaled assembly. General odd-prime telescoping/count and rank-projector argument external from exact matrices as specified. Native F3 packet n2 k2 335 gates/degree29/field degree6/minor1/9,320 bits; n6 k7 13,599 gates/degree462/field degree9/minor6/674,348 bits. Two actual supplied F9 common-zero factor checks with both full proof identities, three independently sampled actual legal extension-field points using paid marked point wrapper,9 quadratic polynomial direct irreducibility controls, original marked T/k syntax wrapper, malformed/truncation/invalid trit rejects. All actual tests exit0. Actual original F3 field-valued proof grammar newly explicit; prior GF2 codec not reused. No full end-to-end formalization of packet parser, primary rank profile, arbitrary p or arithmetic transfer in Lean. No public push.
