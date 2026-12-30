# G3180 — branch-free polynomial Boolean-corrected minor IPS at growing rank defect

**Result.** For actual binary n×n×n tensor with rank budget k=n+c, *arbitrary paid c*, supplied binary third-slice combination A invertible and B combination with rank_F2((A^-1 B)²+A^-1 B)>2c, construct an actual polynomial-size original full circuit IPS certificate deterministically. Unlike G3172 the compiler's fixed polynomial runtime/size does not grow in exponent with c: no enumeration of t assignments, pivots, or c-subsets, no hidden PIT. Criterion entails 2c+1≤n. This extends earlier fixed-defect full-to-sparse separation to root's broader supplied-GF4 high-orbit family with fixed/growing defect (when detector can be found in FP) and explicit growing-defect direct-sum family using their separate actual rank/PCR lower bound. No automatic uniqueness proof compiler, no ordinary P vs NP independence; BRCP/PaidEscape/unary D/public push paused.

## 1. Exact fraction-free correction identity

Original symbolic rank-k expression (no assumed solution): U n×k, V k×n, D=diag(t_l), E=diag(z_l), each t_l and z_l actual binary linear combination of original third factor variables for A and B. Let

    Ã = U D V, B̃ = U E V,
    δ = det Ã, W = V adj(Ã) U,
    Q_L = δ I_k + D W, Q_R = δ I_k + W D.
    H = B̃ adj(Ã) B̃ + δ B̃ = U(E W E + δ E)V.

All signs plus in characteristic2. Exact matrix algebra:

    δ H + U[δ²(E²+E) + E W(D²+D) W E]V
        = U[δ E Q_L E + E Q_R(I+D) W E]V.

For example EWE=EDWE+E(I+D)WE; EDWE=δE²+E Q_L E. Then Q_R(I+D)=δ(I+D)+W(D²+D), giving displayed correction. Algebra valid over arbitrary characteristic-2 commutative ring, including full formal polynomial ring. Lean proves exact ring identity with central determinant scalar; no assumption t,z Boolean in the ring. Crucially E²+E and D²+D are diagonal entries z_l²+z_l and t_l²+t_l, respectively, equal to the same binary combinations of actual third-factor Boolean errors by characteristic2 Frobenius. Thus substitute diagonal matrices Z_E, Z_D built **linearly from actual original Boolean-placeholder coordinates** in those two correction slots.

Why corrected matrix has rank ≤2c formally: work in fraction field of F2[X]. δ≠0 polynomial, since actual selected A slice list nonempty and symbolic factors can specialize first n U/V to identity, t_l=1 there (choose one actual selected third coordinate one, others zero), and remaining U/V zero. With generic Ã invertible,
    δ^-1 D W = D V Ã^-1 U,
    δ^-1 W D = V Ã^-1 U D.
Both are idempotent rank n on k-space: e.g. image of D V Ã^-1 injective and U surjective since U D V invertible; composition is rank n and projects onto that image, and the analogous other map rank n. Lean proves literal rectangular projector idempotence with inverse identity. Thus Q_L,Q_R each rank exactly k−n=c over fraction field (complement projectors). Each right-hand summand factors through a rank-c matrix; rank of sum ≤2c. Every (2c+1) square minor vanishes in fraction field, hence identically in polynomial ring by injective embedding. No inverse or division in certificate circuit; fraction field only external proof of formal zero. No need select common basis or enumerate zeros of t.

## 2. Actual native full IPS packet construction

Actual input A,B binary slice combinations, with A invertible. Since det A=1 over F2, actual B A^-1 B+B = A[(A^-1 B)²+A^-1 B] has same rank. Deterministic binary Gaussian selection of rows I and columns J gives nonzero r×r minor of this actual H, r=2c+1; check exact minor invertible before constructing circuit. No variable pivot enumeration. Original symbolic residual slots Y_A and Y_B are same chosen binary combinations of original CP coordinate placeholders. Set A'=Ã+Y_A, B'=B̃+Y_B; at actual Y they become actual A,B and det A'=1. Let F_shift be determinant of chosen minor of
    det(A')*(B' adj(A') B' + det(A') B').
Then F_shift at actual Y=1. Define
    Jcorr(X,Z)=δ H + U[δ² Z_E + E W Z_D W E]V,
    C_IPS(X,Y,Z)=F_shift + det(Jcorr[I,J]).
At Y,Z=0 both terms equal determinant of same δ H minor, hence cancel. At actual Y,Z, F_shift=1 and corrected minor identically0 by rank argument, hence C_IPS=1. This is exact formal full IPS on original rank/Boolean system, not Boolean-point equivalence. If supplied extension factors actual coordinate common zero and nonbinary values, Boolean lane correction matters (all-Z-zero at that witness would fail as prior).

minorips3180.compile_minor(T,n,k,aslices,bslices,meta=None) checks actual dense shape and binary bits, k≥n, r≤n, selected lists, binary invertible A, actual invertible selected minor. k physically paid by original unary rank lane. Uses original ROOT3099 division-free Berkowitz characteristic polynomial; obtain adjugate with Horner evaluation:
    J=I; for j=1,...,n−1 J=A J + c_j I,
where c_j charpoly coefficient in leading monic order. Characteristic2 Cayley–Hamilton yields A J=det(A)I; for generic invertible A, J=adj(A), hence polynomial equality identically by specialization (classical formal adjugate identity, no inverse evaluation or determinant-zero branching). Each adjugate/det O(n^4) arithmetic gates. With k≤(3n−1)/2 from r≤n, matrix products poly in paid n; chosen minor also Berkowitz O(r^4). Constant/hash-cons simplifications preserve formal char2 equality. Exact degree O(n²): entry δH has degree≤6n+3, correction entries same degree (W degree≤3n−1, Z_D/Z_E linear), determinant minor degree≤r(6n+3); tested syntactic degrees match this bound. Horner intermediate polynomial degree by actual charpoly coefficient recurrence. Actual field degree O(log n), deterministic irreducible generation within that paid guard by prior ROOT3135 routine. Original X/Y/Z indexing, actual last-gate output and gate parser, same actual dense T; **no binary basis pullback needed** (minor of original B A^-1 B+B). Inverse used only to select actual binary numeric minor, never on variable circuit. General source and packet complexity external, no full parser/degree/circuit proof compiler formalized in Lean.

This strictly supersedes G3172's O(k^(c+1)) branch interpolation resource for the same detector, and covers arbitrary growing c. It does not guarantee detector on every negative GF4-identifiable tensor; no certificate solely from Kruskal uniqueness. Given root's separate FP high-pair detector procedure, polynomial compiler whenever assumptions met. If common n active columns of U,V needed, linear matroid intersection with explicit GF4 rank oracles finds a common basis in polynomial time (Cauchy–Binet guarantees existence on invertible A); parent treats that algorithm separately. No NP-hard pivot search assumed. U proves completeness on actual detector guard by fixed FP compiler and true universal-open syntax/pointwise correctness, even if detector chosen from paid supplied data; arbitrary general full IPS completeness remains open. Standard-true full-to-sparse transfer can fail in polynomial cut even with growing c on actual separate rank/PCR lower-bound family (root's growing direct-sum construction), because compact full proof present and sparse proof not. No new rank-additivity or PCR bound asserted here.

## 3. Native exact tests and compression

Actual n5,k6 (c1) identifiable prior G3172 family, same actual original A/B slice masks: 5,880 original gates, degree99, field12, minor3,1,328,009 bits vs prior80,459 gates/23,325,943 bits. Actual n6,k7 (c1) two-pair family:10,896 gates, degree117, field12,minor3,2,612,753 bits vs prior179,029 gates/55,014,047 bits. Actual c2 n6,k8: binary direct sum of three 2×2×2 multiplication tensors plus two genuine nonzero rank-one binary terms whose third vectors e0+e2 and e1+e3 each annihilate A/B selected combos. A slices first of each pair=I, B second=block companion, defect rank6>4. Explicit GF4 8 factors (six trace factors plus two actual extra), all nonzero; verify actual dense original CP equations, no uniqueness/extension minimum claim for this fixture. Original full IPS 12,229 gates, degree195, field13, minor5,2,968,707 bits. All three actual supplied GF4 common-zero coordinate checks and full identity at that witness,12 independent extension-field pairs for both identities, two malformed/failed detector guards. No giant growing-defect q family packet run; asymptotic proof and c2 actual fixture suffice for compiler validation.

Lean Projector3180 four fresh principal checks (0 axiom-free): exact matrix/ring correction with central scalar, actual rectangular right/left projectors, IPS assembly. Ordinary axioms only/no sorryAx. Rank of projector and generic fraction field embedding/minors, Horner adjugate proof and actual codec correctness/complexity external as stated. Not a complete end-to-end Lean arithmetic transfer proof. No public push.
