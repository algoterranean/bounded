import PaperIVTrueFieldCount1080
import Mathlib.Algebra.Polynomial.Degree.SmallDegree
namespace ATG.PaperIVPrimeConstruct1081
open Polynomial ATG.PaperIVFieldCoordinate1080

/-- The code works with actual prime-field residue pairs and no exponential
extension-field arithmetic. Root choice is finite search in the quadratic base. -/
def residues (p : ℕ) : List (ZMod p) := List.map (fun x : ℕ => (x:ZMod p)) (List.range p)
theorem residues_length (p : ℕ) : (residues p).length=p := by simp [residues]
theorem mem_residues (p : ℕ) [NeZero p] (x : ZMod p) : x∈residues p := by
  unfold residues
  exact (List.mem_map (f:=fun n : ℕ => (n:ZMod p))).mpr ⟨x.val,List.mem_range.mpr (ZMod.val_lt x),ZMod.natCast_zmod_val x⟩

def nonsquareTest (p : ℕ) (b : ZMod p) : Bool :=
  (residues p).all fun x => decide (x*x≠b)

theorem nonsquareTest_exact (p : ℕ) [NeZero p] (b : ZMod p) :
    nonsquareTest p b = true ↔ ¬IsSquare b := by
  simp only [nonsquareTest,List.all_eq_true,decide_eq_true_eq,IsSquare,not_exists]
  constructor
  · intro h x hx
    exact h x (mem_residues p x) hx.symm
  · intro h x _ hx
    exact h x hx.symm

def chooseBase (p : ℕ) : Option (ZMod p) :=
  (residues p).find? (nonsquareTest p)

theorem chooseBase_correct (p : ℕ) (hp : Nat.Prime p) (hp2 : p≠2) :
    ∃ b, chooseBase p=some b ∧ Irreducible (X^2-C b : (ZMod p)[X]) := by
  letI : Fact p.Prime := ⟨hp⟩
  obtain ⟨x,hx⟩ := FiniteField.exists_nonsquare (F:=ZMod p)
    (by rw [ZMod.ringChar_zmod_n]; exact hp2)
  have hs : (chooseBase p).isSome := by
    exact List.find?_isSome.mpr ⟨x,mem_residues p x,(nonsquareTest_exact p x).mpr hx⟩
  obtain ⟨b,hb⟩ := Option.isSome_iff_exists.mp hs
  have htest : nonsquareTest p b = true :=
    (List.find?_eq_some_iff_append.mp hb).1
  exact ⟨b,hb,nonsquare_quadratic ((nonsquareTest_exact p b).mp htest)⟩

abbrev Pair (p : ℕ) := ZMod p × ZMod p
def pairMul {p : ℕ} (b : ZMod p) (x y : Pair p) : Pair p :=
  (x.1*y.1+b*x.2*y.2, x.1*y.2+x.2*y.1)
def pairOne (p : ℕ) : Pair p := (1,0)
def pairPow {p : ℕ} (b : ZMod p) (x : Pair p) : ℕ→Pair p
  | 0 => pairOne p
  | n+1 => pairMul b (pairPow b x n) x

noncomputable section
variable {p : ℕ} [Fact p.Prime]
def polyPair (x : Pair p) : (ZMod p)[X] := C x.1 + C x.2 * X
def pairEval (b : ZMod p) (x : Pair p) : AdjoinRoot (X^2-C b : (ZMod p)[X]) :=
  AdjoinRoot.mk _ (polyPair x)
theorem pairEval_one (b : ZMod p) : pairEval b (pairOne p)=1 := by
  simp [pairEval,polyPair,pairOne]
theorem pairEval_mul (b : ZMod p) (x y : Pair p) :
    pairEval b (pairMul b x y) = pairEval b x * pairEval b y := by
  let f : (ZMod p)[X] := X^2-C b
  let r := AdjoinRoot.root f
  have h : AdjoinRoot.mk f f=0 := AdjoinRoot.mk_eq_zero.mpr dvd_rfl
  change AdjoinRoot.mk f (X^2-C b)=0 at h
  rw [map_sub,map_pow,AdjoinRoot.mk_X,AdjoinRoot.mk_C] at h
  have hr : r^2=AdjoinRoot.of f b := sub_eq_zero.mp h
  simp only [pairEval,polyPair,pairMul,map_add,map_mul,AdjoinRoot.mk_C,AdjoinRoot.mk_X]
  change _ = _
  calc
    _ = AdjoinRoot.of f x.1 * AdjoinRoot.of f y.1 +
      (AdjoinRoot.of f b)*(AdjoinRoot.of f x.2)*(AdjoinRoot.of f y.2) +
      (AdjoinRoot.of f x.1 * AdjoinRoot.of f y.2 + AdjoinRoot.of f x.2 * AdjoinRoot.of f y.1)*r := by
        rfl
    _ = _ := by rw [← hr]; ring

theorem pairEval_pow (b : ZMod p) (x : Pair p) (n : ℕ) :
    pairEval b (pairPow b x n) = pairEval b x ^ n := by
  induction n with
  | zero => simp [pairPow,pairEval_one]
  | succ n ih =>
    rw [pairPow,pairEval_mul,ih]
    exact (pow_succ (pairEval b x) n).symm

theorem polyPair_degree (x : Pair p) : (polyPair x).degree≤1 := by
  unfold polyPair
  apply degree_add_le_of_degree_le
  · exact degree_C_le.trans (by simp)
  · apply degree_le_natDegree.trans
    norm_cast
    have hc : (C x.2).natDegree=0 := natDegree_C _
    have hx : (X:(ZMod p)[X]).natDegree=1 := natDegree_X
    exact natDegree_mul_le.trans (by rw [hc,hx]; decide)

theorem pairEval_injective (b : ZMod p) : Function.Injective (pairEval b) := by
  intro x y h
  let f : (ZMod p)[X] := X^2-C b
  have hm : f.Monic := quadraticMonic b
  have hd : f.degree = 2 :=
    (degree_eq_iff_natDegree_eq_of_pos (by decide : 0<2)).mpr natDegree_X_pow_sub_C
  have hx : (polyPair x).degree<f.degree := by rw [hd]; exact (polyPair_degree x).trans_lt (by decide)
  have hy : (polyPair y).degree<f.degree := by rw [hd]; exact (polyPair_degree y).trans_lt (by decide)
  have h' := congrArg (AdjoinRoot.modByMonicHom hm) h
  change AdjoinRoot.modByMonicHom hm (AdjoinRoot.mk f (polyPair x)) =
    AdjoinRoot.modByMonicHom hm (AdjoinRoot.mk f (polyPair y)) at h'
  rw [AdjoinRoot.modByMonicHom_mk,AdjoinRoot.modByMonicHom_mk,
      (modByMonic_eq_self_iff hm).mpr hx,(modByMonic_eq_self_iff hm).mpr hy] at h'
  have h0 := congrArg (fun g : (ZMod p)[X] => g.coeff 0) h'
  have h1 := congrArg (fun g : (ZMod p)[X] => g.coeff 1) h'
  exact Prod.ext (by simpa [polyPair,coeff_mul_X] using h0) (by simpa [polyPair,coeff_mul_X] using h1)

theorem pairEval_surjective (b : ZMod p) : Function.Surjective (pairEval b) := by
  intro x
  let f : (ZMod p)[X] := X^2-C b
  have hm : f.Monic := quadraticMonic b
  let g := AdjoinRoot.modByMonicHom hm x
  have hd : f.degree = 2 :=
    (degree_eq_iff_natDegree_eq_of_pos (by decide : 0<2)).mpr natDegree_X_pow_sub_C
  have hg : g.degree<2 := by
    obtain ⟨u,hu⟩ := AdjoinRoot.mk_surjective x
    dsimp [g]
    rw [← hu,AdjoinRoot.modByMonicHom_mk,← hd]
    exact degree_modByMonic_lt _ hm
  have hg' : g.degree≤1 := by
    by_cases hz : g=0
    · simp [hz]
    · have hl : g.natDegree < 2 := (natDegree_lt_iff_degree_lt hz).mpr hg
      exact degree_le_natDegree.trans (WithBot.coe_le_coe.mpr (by omega : g.natDegree≤1))
  refine ⟨(g.coeff 0,g.coeff 1),?_⟩
  change AdjoinRoot.mk f (polyPair (g.coeff 0,g.coeff 1))=x
  have he : polyPair (g.coeff 0,g.coeff 1)=g := by
    unfold polyPair
    rw [add_comm]
    exact (eq_X_add_C_of_degree_le_one hg').symm
  rw [he]
  exact AdjoinRoot.mk_leftInverse hm x

end
#print axioms residues_length
#print axioms mem_residues
#print axioms nonsquareTest_exact
#print axioms chooseBase_correct
#print axioms pairEval_one
#print axioms pairEval_mul
#print axioms pairEval_pow
#print axioms polyPair_degree
#print axioms pairEval_injective
#print axioms pairEval_surjective
end ATG.PaperIVPrimeConstruct1081
