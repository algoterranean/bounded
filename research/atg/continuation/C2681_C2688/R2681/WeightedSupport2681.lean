import GraphTransfer2673

/-! Actual per-port positive paid coefficients, rather than only unit
arithmetic sources. Graph masks are the original circuit source bits. -/
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2
open FeasibleLowerBounds.Internal
open FeasibleLowerBounds.Internal.Word Word.Bootstrap Word.Bootstrap.Jerabek
open FeasibleLowerBounds.Internal.Oliveira
open FeasibleLowerBounds.Internal.Restriction
open FirstOrder FirstOrder.Language
namespace R2681
open Link R2665 R2673
variable {Γ : List Sort2}
variable (M : VPVModel.{0})

abbrev MaskArgs : List Sort2 := [.num,.num,.str,.str]
def maskSpec : Sigma0BFormula (Matrix.Cell MaskArgs) :=
  let j := LFPNumTerm.var (Γ := Matrix.Cell MaskArgs) .here
  let i := LFPNumTerm.var (Γ := Matrix.Cell MaskArgs) (.there .here)
  let v := LFPNumTerm.var (Γ := Matrix.Cell MaskArgs) (.there (.there .here))
  let F := LFPStrTerm.svar (Γ := Matrix.Cell MaskArgs) (.there (.there (.there (.there .here))))
  let P := LFPStrTerm.svar (Γ := Matrix.Cell MaskArgs) (.there (.there (.there (.there (.there .here)))))
  .and (.bit F i) (.bit P (.add (.mul i v) j))

def maskCore : LFPStrTerm MaskArgs :=
  Matrix.term maskSpec (.var .here) (.var (.there .here))

def maskTerm (v n : LFPNumTerm Γ) (F P : LFPStrTerm Γ) : LFPStrTerm Γ :=
  (Sub.pushN v (Sub.pushN n (Sub.pushS F (Sub.pushS P Sub.empty)))).strT maskCore

def maskData (v n : M.Num) (F P : M.Str) : Context M MaskArgs :=
  ScopedEnv.cons v (ScopedEnv.cons n (ScopedEnv.cons F (Count.on M P)))

def maskedBank (v n : M.Num) (F P : M.Str) : M.Str :=
  Matrix.make M maskSpec (maskData M v n F P) v n

theorem maskTerm_spec (v n : LFPNumTerm Γ) (F P : LFPStrTerm Γ) (ρ : Context M Γ) :
    (maskTerm v n F P).eval M.toLFPInterp ρ =
      maskedBank M (v.eval M.toLFPInterp ρ) (n.eval M.toLFPInterp ρ)
        (F.eval M.toLFPInterp ρ) (P.eval M.toLFPInterp ρ) := by
  let σ := ((((Sub.empty_match M ρ).pushS P).pushS F).pushN n).pushN v
  rw [maskTerm,σ.evalS,maskCore,Matrix.term_spec]
  rfl

theorem mask_cell (v n : M.Num) (F P : M.Str) {i j : M.Num}
    (hi : M.lt i n) (hj : M.lt j v) :
    M.bit (row M (maskedBank M v n F P) v i) j ↔
      M.bit F i ∧ M.bit P (coord M v i j) := by
  rw [entry,and_iff_right hj,maskedBank,Matrix.at_cell _ _ _ _ _ hi hj]
  rfl

theorem mask_row (v n : M.Num) (F P : M.Str) {i : M.Num}
    (hi : M.lt i n) (hf : M.bit F i) :
    row M (maskedBank M v n F P) v i = row M P v i := by
  apply M.str_ext
  intro j
  by_cases hj : M.lt j v
  · rw [mask_cell M v n F P hi hj,entry,and_iff_right hj,and_iff_right hf]
  · rw [entry,entry]
    simp [hj]

theorem mask_support (v n : M.Num) (F P : M.Str) {i : M.Num}
    (hi : M.lt i n) (hp : M.len (row M P v i) ≠ M.zero) :
    rel M (row M F M.one i) (row M (maskedBank M v n F P) v i) := by
  rw [rel,single_bit_row]
  constructor
  · intro hf
    rw [mask_row M v n F P hi hf]
    exact hp
  · intro hn
    by_contra hf
    apply hn
    have he := leFromBits M (X := row M (maskedBank M v n F P) v i) (n := M.zero) (fun j hj => by
      have hlt := ((entry M _ _ _ _).mp hj).1
      exact (hf ((mask_cell M v n F P hi hlt).mp hj).1).elim)
    exact M.b7 _ _ he (M.b9 _)

def goodBank (v n : LFPNumTerm Γ) (P : LFPStrTerm Γ) : OpenFormula Γ :=
  let sh : Sub Γ (.num :: Γ) := Sub.lift (fun i => .there i)
  .not (Matrix.someBelow n (.eqNum (.len (rowTerm (sh.strT P) (sh.natT v) (.var .here))) .zero))

theorem goodBank_spec (v n : LFPNumTerm Γ) (P : LFPStrTerm Γ) (ρ : Context M Γ) :
    (goodBank v n P).Realize M.toLFPInterp ρ ↔
    ∀ i, M.lt i (n.eval M.toLFPInterp ρ) →
      M.len (row M (P.eval M.toLFPInterp ρ) (v.eval M.toLFPInterp ρ) i) ≠ M.zero := by
  unfold goodBank
  rw [OpenFormula.Realize,Matrix.someBelow_iff]
  have h (i : M.Num) :
      (Sub.lift (fun j => .there j) : Sub Γ (.num :: Γ)).Matches M.toLFPInterp (ScopedEnv.cons i ρ) ρ :=
    ⟨fun _ => rfl,fun _ => rfl⟩
  constructor
  · intro hn i hi he
    apply hn
    refine ⟨i,hi,?_⟩
    simp only [OpenFormula.Realize,LFPNumTerm.eval,rowTerm_spec,(h i).evalS,(h i).evalN]
    exact he
  · rintro hp ⟨i,hi,he⟩
    apply hp i hi
    simp only [OpenFormula.Realize,LFPNumTerm.eval,rowTerm_spec,(h i).evalS,(h i).evalN] at he
    exact he

variable (J : Board M) (w v : M.Num) (PL PR G : M.Str)
def positiveBank :=
  (∀ i, M.lt i (M.add J.D.H M.one) → M.len (row M PL v i) ≠ M.zero) ∧
  (∀ i, M.lt i J.D.H → M.len (row M PR v i) ≠ M.zero)

def leftWeighted := maskedBank M v (M.add J.D.H M.one) (leftBool M J w G) PL
def rightWeighted := maskedBank M v J.D.H (rightBool M J w G) PR

def weightedArith : Prop :=
  M.len (J.D.out v (leftWeighted M J w v PL G)
      (arithRun M J.D v (leftWeighted M J w v PL G) (rightWeighted M J w v PR G))) ≠ M.zero

theorem weighted_support (hv : v ≠ M.zero) (hp : positiveBank M J v PL PR) :
    J.yes w G ↔ weightedArith M J w v PL PR G := by
  apply out_support M J.D v _ _ _ _ hv
  exact ⟨fun i hi => mask_support M v _ _ _ ((M.b11 _ _).mp hi) (hp.1 i ((M.b11 _ _).mp hi)),
    fun i hi => mask_support M v _ _ _ hi (hp.2 i hi)⟩

theorem weighted_lower (ℓ : ℕ) : ∃ N : ℕ, ∀ (B : VPVModel.{0}) (n cap : B.Num)
    (K : Board B) (L R : B.Str), cap ≠ B.zero → positiveBank B K cap L R →
    B.le (Small.num B N) n → K.valid n → B.le K.D.H (Descent.pow B n ℓ) →
    ∃ E : B.Str, Graph.simple B n E ∧
      ¬ (weightedArith B K n cap L R E ↔ Graph.has B n E (max 2 ℓ+1)) := by
  obtain ⟨N,h⟩ := Inputs.fixed_error.{0} ℓ
  refine ⟨N,fun B n cap K L R hc hp hn hk hs => ?_⟩
  have he := h B n K hn hk hs
  refine ⟨_,he.1,fun hyes => he.2 ((weighted_support B K n cap L R _ hc hp).trans hyes)⟩

#print axioms maskTerm_spec
#print axioms mask_cell
#print axioms mask_row
#print axioms mask_support
#print axioms goodBank_spec
#print axioms weighted_support
#print axioms weighted_lower
end R2681
