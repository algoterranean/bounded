# G3156 — polynomial full circuit IPS for actual field-split family; unconditional full-to-sparse gap

**Result.** The exact ROOT3151 field-split family T_d=D_d⊕S (S slices I and binary companion M of x²+x+1), binary threshold k=d+2, has polynomial-size uniformly constructible full circuit IPS refutations using original Boolean placeholder lane. Therefore the statement "every accepted full circuit IPS of the split-family instance admits an accepted sparse NS (or PCR) certificate for the same original instance" is unconditionally independent of U_b/full T₂ and included compatible bounded theories, by prior ROOT3151 exponential sparse lower bound and the very same principal polynomial-cut model. Standard truth by soundness and Boolean Nullstellensatz completeness; in that cut actual full certificate and supplied GF4 witness are present, no sparse certificate. Moreover U proves existence of a full circuit IPS on this explicit family via the actual FP compiler and open pointwise correctness. Genuine proof-system separation on actual finite-field-only obstructions, not unrestricted full IPS completeness/unprovability, ordinary P vs NP independence, or new general rank additivity.

## 1. General square slice criterion

Any binary k×k×k tensor with requested rank k qualifies if an explicitly given binary combination of third slices A equals I_k and another third slice B has (B²+B)_ij=1 for a specified entry. In a hypothetical rank-k expression let U rows first-mode coordinates/columns factor index, V rows factor index/columns second-mode coordinates, third factor t_l linear combination selected by A, z_l selected by B. Literal CP slice arrays at variable factors X are

    Ã=U D V, B̃=U E V,
    D=diag(t_l), E=diag(z_l).

Let R_l=∏_{h≠l}t_h, K=det(U)det(V), a=det(Ã)=K∏_h t_h, H_l=K U_il V_lj R_l. All expressions use products and sums over paid factor count, not enumerating pivots, no inverse. Over every characteristic-2 commutative ring (including full formal polynomial ring), adjugate multiplicativity and A adj(A)=det(A)I give

    B̃ adj(Ã) B̃ = K U E adj(D) E V.
    F(Ã,B̃) := (B̃ adj(Ã) B̃ + det(Ã) B̃)_ij
             = Σ_l H_l (z_l² + z_l t_l).

Diagonal adjugate entries R_l; determinant identity valid even singular. Multiply by a, using a=K R_l t_l:

    G(Ã,B̃) := a F(Ã,B̃)
      = Σ_l a H_l(z_l²+z_l) + Σ_l H_l z_l K R_l (t_l²+t_l).

This exact algebra is essential: avoids falsely replacing t_l by1 without paying Boolean equations or dividing by determinant. Since t_l is a binary linear combination of specific third coordinates, t_l²+t_l equals the same linear combination of real Boolean error equations (2=0), and z_l²+z_l is one original Boolean error.

Let original Y_i,j,h formal coordinate error placeholders equal T_i,j,h+CP_i,j,h at actual substitution. Form A'=Ã+Y_A, B'=B̃+Y_B (Y_A exactly same selected slice sum of original Y, Y_B actual selected slice). At actual residual substitution A'=I, B'=B; at zero Y they equal Ã and B̃. Let Corr(X,Z) be above RHS with genuine Boolean placeholders Z in place of errors, using original factor-coordinate indexing. Define actual full IPS circuit

    C(X,Y,Z)=G(A',B')+G(Ã,B̃)+Corr(X,Z).

At Y,Z=0 each G cancels and Corr is zero. At actual substitution, G(A',B')=1 by slice guard, Corr equals G(Ã,B̃) by formal algebra, hence C=1. These are formal polynomial identities over F2, not only sampled Boolean or finite field evaluations. Supplied GF4 factors of genuine split instance make all coordinate errors zero, some Boolean errors nonzero; without Boolean lane full IPS cannot exist, as ROOT3143. Constructed proof uses necessary finite-ground-field information.

## 2. Polynomial circuit, original packet and field guard

Avoid computing all adjugate minors: standard bordered determinant identity in char2,

    (B adj(A) B)_ij = det [[A, B[:,j]],[B[i,:],0]],

by cofactor expansion, sign immaterial (char2), valid even singular. Each G with two division-free determinants of order k and k+1, plus scalar products. Native original ROOT3099 Berkowitz circuit computes each determinant with O(k^4) gates and polynomial intermediate syntactic degree for low-degree entries. Build Ã/B̃ from U,V and linear t,z (equivalent exactly to sums of CP slice monomials), Y_A from original error slice bits, compute det U,det V, products R_l,H_l and correction linear Z. Total O(k^4)+O(k³)+selected-slice cost, degree O(k) (actual syntactic degree 6k+3 tested). No pivot enumeration, inverse variable matrix, division, dense monomial expansion or randomized correctness assumption. Deterministic field choice with extension degree O(log k) by exhaustive monic candidates and actual FP irreducibility check polynomial in explicit k (not generic irreducible generation for arbitrary circuit exponential degree). Use original ROOT3063 gate parser, explicit input lanes X/Y/Z exact original widths, last-gate output, original field polynomial/degree guard and literal packet. Packet length polynomial in actual tensor, paid k, selected slices and indexing. Shape/dimension/actual A=I and B²+B entry guard checked before compiler; generalized API sliceips3156.compile_ips(T,d,k,aslices,bslice,i,j=None) returns literal original full IPS packet or None. Proof formal identity guaranteed by explicit algebra, not proof-search/PIT.

## 3. Application and transfer

T_d with k=d+2: select third slices 0,...,d (d scalar diagonal slices plus first S slice), sum I_k. B third index d+1 has zero diagonal block and M on S; M²+M=I₂, i=j=d. Compiler succeeds uniformly, polynomial proof for every d (including nonstandard d in U via actual fixed FP map and true universal-open syntax/pointwise correctness implications). ROOT3151 supplies actual GF4 k-term witness and exponential sparse proof lower bound over binary field, all flattenings k. Standard-true full-to-sparse transfer fails in prior polynomial bitlength cut even with original complete full certificate named. This is unconditional and applies to NS/PCR usual paid explicit monomial formats. Full IPS strictly more efficiently refutable on this family, and U proves family completeness with actual compiler; no analogous proof of sparse family completeness in U_b. General standard-true transfer among split instances with supplied full proof likewise fails with one parameter in cut.

Same criterion extends to ROOT3159 first power family T=D_d⊕S^{⊗r}, d=2^r, k=2d=side dimension. Select d diagonal slices and all-zero core third-mode index (I^{⊗r}), B core slice with exactly one digit1 (M⊗I^{⊗(r−1)}), Boolean idempotency defect I on core. Actual polynomial compiler on paid dense dimensions. This does NOT immediately apply to pure power (D₂⊕S)^{⊗r} whose chosen rank threshold exceeds side dimension for r>1; square saturation k=side essential. Parent handles power-family rank/NS bound independently.

Known adjugate/Berkowitz identities classical, no novelty claim. Candidate contribution explicit circuit certificate for original split rank equations, exploiting Boolean lane to obtain unconditional proof-size/independence separation from prior sparse PCR bound. No implication about general full IPS/PCR equivalence, general D, P vs NP, arbitrary tensor rank direct sums. No BRCP/PaidEscape/unary D/public push.

## 4. Verification
Final Lean 4.26.0 six fresh principal checks (0 axiom-free), ordinary axioms/no sorryAx: actual matrix adjugate multiplication factor, determinant product and diagonal coordinate formula over arbitrary commutative rings, scalar char2 correction, finite sum correction and IPS assembly. The bordered cofactor formula, Berkowitz algorithm proof and full byte compiler/resource/theory transfer external as specified. Native d=0..4 five actual paid original packets: (d,k,gates,syntactic degree,field degree,packet bits) (0,2,301,15,9,42131), (1,3,814,21,10,132181), (2,4,1855,27,10,336925), (3,5,3724,33,10,740245), (4,6,6793,39,10,1445429). 25 actual extension-field pairs for both identities, independently exact symbolic formal monomial identities on S alone, five actual supplied GF4 common-zero witness and Boolean-lane checks, five positive guard rejects. Source compiler generalized to actual valid square slice criteria. No entire proof transfer/modeled arithmetic formalization in Lean. No push.
