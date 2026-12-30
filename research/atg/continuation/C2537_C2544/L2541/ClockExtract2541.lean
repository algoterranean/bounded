import ClockLocal2541
namespace ATG.PAResearch.L2541
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open Arithmetic (feval beta)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "M" => actual_PA_words A P
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0

-- Literal pure arithmetic selection of a native paid clock row.
def rowD : DFormula :=
  dand (dle (.var 0) (.var 2))
    (bitD (.var 3) (.add (.mul (.var 1) (.succ (.var 2))) (.var 0)))

def rowEnv (τ W:A.α) : A.Env := fun i=>if i=0 then τ else W

theorem rowD_actual (i v τ W:A.α) :
    feval A (Arithmetic.push v (Arithmetic.push i (rowEnv A τ W))) rowD ↔
    leP A v τ ∧ (M).bit (A.add (A.mul i (A.succ τ)) v) W := by
  rw [←feval_expanded A C0]
  unfold rowD
  rw [Arithmetic.dand_eval,Arithmetic.dle_eval E H,bitD_internal E H Q]
  rfl

def CapSeq (b τ d a c:A.α) : Prop :=
  beta E a c A.zero=oneA A ∧ beta E a c d=τ ∧
  (∀i,leP A i d→leP A (beta E a c i) τ) ∧
  (∀i,ltP A i d→ beta E a c (A.succ i)=clip A (A.mul b (beta E a c i)) τ)

-- Direct extraction of canonical arithmetic β-clock from the original paid
-- historical bit rectangle, valid in every actual PA model.
theorem extract_cap (b τ d W:A.α) (h:ClockLocalExact A P b τ d W) :
    ∃a c,CapSeq A P b τ d a c := by
  obtain ⟨_,_,hτ,hzero,hlast,hrows,hstep⟩:=h
  have htotal : ∀i,ltP A i (A.succ d)→∃v,feval A
      (Arithmetic.push v (Arithmetic.push i (rowEnv A τ W))) rowD := by
    intro i hi
    have hle:leP A i d := by
      rcases (lt_succ_cases A C0 _ _).mp hi with h|h
      · exact lt_le A _ _ h
      · rw [h]; exact ATG.PAResearch.L2525.le_refl A C0 _
    obtain ⟨v,hv,hbit⟩:=hrows i hle
    exact ⟨v,(rowD_actual A P i v τ W).mpr ⟨hv,(hbit v hv).mpr rfl⟩⟩
  obtain ⟨a,c,hcollect⟩:=actual_PA_collect A P rowD (rowEnv A τ W) (A.succ d) htotal
  have hval : ∀i,leP A i d→ leP A (beta E a c i) τ ∧
      (M).bit (A.add (A.mul i (A.succ τ)) (beta E a c i)) W := by
    intro i hi
    have hlt:ltP A i (A.succ d) := (lt_succ_cases A C0 _ _).mpr
      (by rcases (trichotomy A C0 i d) with hl|he|hg
          · exact Or.inl hl
          · exact Or.inr he
          · exact False.elim (lt_not_le A C0 _ _ hg hi))
    exact (rowD_actual A P _ _ _ _).mp (hcollect _ hlt)
  have hrowEq : ∀i v,leP A i d→leP A v τ→
    (M).bit (A.add (A.mul i (A.succ τ)) v) W→ v=beta E a c i := by
    intro i v hi hv hb
    obtain ⟨r,hr,hbits⟩:=hrows i hi
    have hv1: v=r := (hbits v hv).mp hb
    have hv2: beta E a c i=r := (hbits _ (hval i hi).1).mp (hval i hi).2
    exact hv1.trans hv2.symm
  refine ⟨a,c,?_,?_,fun i hi=>(hval i hi).1,?_⟩
  · symm
    apply hrowEq A.zero (oneA A) (zero_le A C0 _) hτ
    rw [zero_mul A C0,zero_add A C0]
    exact hzero
  · symm
    exact hrowEq d τ (ATG.PAResearch.L2525.le_refl A C0 _) (ATG.PAResearch.L2525.le_refl A C0 _) hlast
  · intro i hi
    exact hstep i hi _ (hval i (lt_le A _ _ hi)).1 _
      (hval _ ((succ_le_lt A C0 _ _).mpr hi)).1
      (hval i (lt_le A _ _ hi)).2 (hval _ ((succ_le_lt A C0 _ _).mpr hi)).2

theorem paid_clock_extract (b τ d W:A.α)
    (h:Eval M (envClock A P b τ d) (fun _=>W) PaperI.NativeFormula.clockFormula) :
    ∃ a c,CapSeq A P b τ d a c :=
  extract_cap A P b τ d W ((clockFormula_actual_PA A P b τ d W).mp h)

#print axioms rowD_actual
#print axioms extract_cap
#print axioms paid_clock_extract
end ATG.PAResearch.L2541
