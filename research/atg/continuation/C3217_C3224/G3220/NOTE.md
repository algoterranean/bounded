# G3220 — direct feasible Boolean proof template for the actual tight Frobenius tensor detector

## Result / limitation relevant to Oliveira

The genuine G3196 detector-negative rank family admits a **polynomial-size Extended Frege refutation of its ordinary finite-field decomposition feasibility CNF** (with standard one-hot field arithmetic gate definitions). The argument bypasses full IPS identity testing entirely, using explicit rectangular left-inverse matrices and a feasible elimination derivation. This is an external polynomial EF proof template, with native exact arithmetic gate/CNF source and checked Lean local identities; **not** a serialized EF proof checked by the historical EF parser. It applies to fixed p or variable physically paid p≤n. This is a negative result for using the field-gap/sparse NS/PCR lower bound as an EF lower bound: that very source class has short EF proofs. Its proof is about actual rank feasibility, not arbitrary IPS→EF simulation, and does not settle Oliveira Open Problem 5.14 for all propositional tautologies (or 5.8).

We re-read Oliveira [Complexity Theory Column 118](https://arxiv.org/html/2504.04416v1), §5.2.2: Lemmas 5.9–5.12 construct a cofinal PV model with all tautologies internally EF-provable, but without one exterior polynomial cap; Theorem 5.13 handles superpolynomial lower bounds and Problem 5.14 asks fixed-polynomial lower-bound nonproof. An explicit hard/easy rank-derived source could only help if its EF or model coverage were relevant to arbitrary hard tautologies; the present detector proof goes in the easy direction. Producing an EF upper for this family alone cannot refute all fixed polynomial EF lower bounds as formalized in the survey. The sparse size gap from ROOT3199/G3212 is genuine but does not imply hard general Boolean proofs.

This proof uses established feasible linear algebra, especially Soltys–Cook [The Proof Complexity of Linear Algebra, APAL 130 (2004), 277–323](https://www.sciencedirect.com/science/article/pii/S0168007204000648), and Cook–Nguyen [Logical Foundations of Proof Complexity](https://www.karlin.mff.cuni.cz/~krajicek/cook-nguyen.pdf), Introduction, which discusses the efficient propositional proof of square reverse inverse identities. We give an explicit rectangular elimination argument instead of assuming any particular finite-field extension of a GF2 result. The rank-specific contribution is the explicit reduction from the tight Frobenius detector to the elementary inverse contradiction; neither Gaussian elimination nor its EF feasibility is novel.

## 1. Constructive rank contradiction without determinant PIT

All matrices are over F_p. Actual input is dense tensor T, k=n+c, fixed actual slice masks giving invertible A and B; assume the original rank-k decomposition variables satisfy the original coordinate equations. Their two slices then have

    A = U D V,  B = U E V,

where U is n×k, V k×n, D,E are diagonal k×k third-factor mask evaluations. Put C=A⁻¹B (fixed), F=DV (k×n), S=A⁻¹U (n×k), Q=I_k−FS. Thus SF=I_n, Q²=Q, QF=0, SQ=0. Define L=D^{p−2}E and M=−D^{p−1}. The p=2 convention D^0=I is valid even for zero diagonal entries. Every diagonal entry is in F_p, so D^p=D and L^p=L. The displacement G=FC−LF satisfies

    G=M Q E V.

For clarity, on arbitrary candidate values with residuals not necessarily zero the exact error formula is

    G−M Q E V = F A⁻¹(B−UEV)+(D−D^p)V S E V.

This follows by expanding Q and M, and using D^{p−1}F=D^p V. The formula is an actual polynomial identity with fixed A⁻¹ (not a division by variable determinant). Similarly SF−I=A⁻¹(UDV−A). These are ring identities, with all shape-correct matrix products.

By telescoping powers,

    F(C^p−C) = (L^p−L)F + Σ_{j=0}^{p−1} L^j G C^{p−1−j}−G.

Multiply by S, use L^p=L and SF=I, and combine j=0 with −G:

    H := C^p−C = Σ_{j<p} T_j Q R_j,
    T_j = S L^j M,
    R_0 = E V (C^{p−1}−I),   R_j = E V C^{p−1−j} for j>0.

Now the actual guard rank(H)>pc gives an r×r invertible minor with r=pc+1; select fixed column injection J and row selector I, and fixed inverse K=(I H J)⁻¹. Let L0=K I, so L0 H J=I_r. All these latter choices are numeric polynomial-time operations on the supplied actual tensor/masks before constructing the proof; their exact numerical identities can be checked in the proof by ordinary field table evaluation.

Define explicitly the block maps W and W':

    W(x,(y_j)_{j<p}) = (Q R_j J x + F y_j)_{j<p},
    W'(z)_x         = Σ_{j<p} L0 T_j Q z_j,
    W'(z)_{y_j}     = S z_j.

The source only uses explicit finite-field arithmetic circuits on the original factor variables. The four classes of blocks of W'W evaluate as follows:

* top-left = Σ L0 T_j Q² R_j J = L0 H J = I_r;
* top-right j = L0 T_j Q F = 0;
* bottom-left j = S Q R_j J = 0;
* bottom-right j,l = δ_jl SF = δ_jl I_n.

So W'W=I_(r+pn), yet W has only pk rows and r+pn=pk+1 columns. This is a concrete rectangular inverse contradiction even at growing defect c. No arbitrary symbolic rank witness, minors of candidate-dependent matrices, division by candidate pivots inside this algebraic reduction, complex PIT, or certificate-size-to-EF inference is used. The local inverse contradiction proof below handles variable data.

## 2. Feasible rectangular inverse proof and EF carrier

For matrices W of shape m×a, L' of shape a×m, with m<a, suppose L'W=I_a. Iteratively shrink by one row and column. The first column of W has some nonzero entry, since the first row of the left inverse times that column is 1. Choose its first nonzero row, swap to row0 and swap the matching columns of L'. This preserves the product. Write c_0=0 and c_j=W[0,j]/W[0,0] for j>0. The division here is an actual finite-field table function on a nonzero pivot; totalize it arbitrarily at zero, which cannot occur under the premise. With E=I−e_0 cᵀ, E⁻¹=I+e_0 cᵀ, their product is I because c_0=0. Replace W by W E and L' by E⁻¹ L'. The product is still I_a. Row0 of W E has all trailing entries zero. Remove its first row and column, and the first row and column of E⁻¹L'. The retained product is exactly the trailing (a−1)×(a−1) block of I_a: the only dropped summand was L'[i,0]W[0,j]=0 for j>0. Iterate m times; terminal 0×(a−m) right factor cannot have left inverse, since the diagonal entry of the product is the empty sum 0 instead of 1.

This iteration has a polynomial-size EF proof, not the exponential expansion of a decision tree. For each stage, introduce extension gates for the current matrices, first-nonzero row selector, row swap, finite-field inverse/column ops, and next matrices. Use m possible selector cases, each with polynomially many entry identities, **merge immediately** to a proof of the common next-stage left-inverse invariant. No multiplication of branch counts across stages. The selector cases are exhaustive under the current invariant because all-zero first column contradicts one dot equality; simple OR of the onehot cases, polynomial EF disjunction elimination. Stage count ≤pk=poly(n,p). Each field gate can use p onehot bits and a p² local truth table. Every entrywise ring rewrite used above (including inverses of actual nonzero field elements, associativity/distributivity and pth powers) can be proved from these finite truth tables in size polynomial in p and the explicitly written scalar expressions. Onehot gate correctness follows by case splitting on the p or p² possible input values, and arithmetic ring axioms by p³ local cases. Matrix multiplication associativity expands polynomially many scalar summands per entry; reordering and distributing those explicit terms takes polynomially many elementary rewrites, with extension symbols preserving shared intermediate matrices. Telescoping p powers is a p-step sequence of these matrix identities, not a fully expanded product of p matrices. All dimensions and loop counts polynomial in paid p,n,k (under the actual detector k≤n+n/p). This supplies an external uniform polynomial EF proof template from the exact original residual CNF. It uses no general reflection or IPS PIT axiom, no dyadic field hypothesis beyond actual finite prime p.

The native source `gate_rows` includes onehot and gate definitions for the actual original coordinate and field residuals and for W/W' and their product. Only actual original residuals are constrained to zero; **W'W=I is not inserted as an axiom**. Gate rows are definitional extension and can either be present in the original standard arithmetic-circuit feasibility CNF, or be added in EF via extension definitions of the output bits as ORs of the correct input-value tuples. All field inputs are onehot, so this extension preserves satisfiability. The conclusion is a mathematical polynomial bound for this natural precise propositional encoding, not a claim about every arbitrary encoding or a checked output from the historical EF proof-record serializer.

## 3. Native controls and Lean scope

`rect3220.py` constructs the original X input arithmetic gate ledger of G3196 type, actual tensor residuals in their exact original order, and the two explicit rectangular matrices plus their product. All original equations use tensor coefficient minus sum of rank-one contributions and x^p−x, with actual finite-field values and masks. `gate_rows` yields ordinary signed one-index CNF rows; original residuals zero are the only extra unit conditions, other than literal constant gate constraints. This is an actual standard one-hot gate CNF, not a new historical raw-code/Val alias. `shrink` performs the explicit elimination step over the real numerical matrices, checking the first nonzero pivot/row0 zeros, and returns both full transformed matrices and their trailing submatrices.

Finite controls on the G3196 actual detector-negative p3 n4k5 and p5 n6k7 instances: arithmetic ledger 4,576 and 20,785 gates, real rectangular dimensions 15×16 and 35×36, definitional onehot CNF 59,048 and 745,332 clauses. On arbitrary invalid assignments all original residual evaluations exactly match G3196, each native block product equals the explicit block formula, and the exact displacement residual identity passes. All gate clauses are satisfied on the actual gate evaluation; only 36 and 178 original residual zero units fail. We do not pretend to exhibit a valid factor assignment to these unsatisfiable base-field inputs. A separate actual valid F3 rank≤k decomposition with n3 k4 and r1 within its true detector bound gives W12×10 and a genuine left inverse on all actual gates; all original residuals vanish. Ten successive elimination steps validate the exact maintained product and trailing identity. 526 additional block and arbitrary off-invariant elimination transport checks, where the transformed product is independently compared with E⁻¹(L'W)E. Such tests establish exact physical source behavior, not by themselves a proof of the asymptotic EF bound.

`Split3220.lean` checks the general split inverse property using additive maps between distinct types (including the complete p-indexed sum and both component outputs), projection/annihilation identities, column elementary inverse identity, one block-ring displacement error and trailing-product identity. The external proof extends these kernels to the actual finite matrix dimensions/gate source and the EF template. No full Lean formalization of EF's checker or all proof-line construction is asserted.

All six new Lean prints checked with pinned 4.26.0, no sorryAx, no axiom-free endpoint; standard axioms propext/Quot.sound/Classical.choice only. Native controls exit0. Replay from repo root:

```sh
D=research/atg/continuation/C3217_C3224/G3220
MP=$(find .replication/mathlib4/.lake -path '*/build/lib/lean' -type d|paste -sd:)
LEAN_PATH=$MP ../toolchains/lean-4.26.0-linux/bin/lean "$D/Split3220.lean"
python "$D/controls.py"
(cd "$D" && sha256sum -c SHA256SUMS)
```
