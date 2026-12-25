import PaperIIIInterpreterCommandView

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterGrant
open PaperI.NativeFormula
open ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1500000

def onlyW (p : P) : P := fun b=>subBound (fun i=>.var i) (fun _=>0) (p b)
theorem eval_onlyW (M : Model) (ns : NEnv M) (ss : SEnv M) (p : P) (b : Nat) :
    Eval M ns ss (onlyW p b) ↔ Eval M ns (fun _=>ss 0) (p b) := by
  rw [onlyW,eval_subBound]
  rfl

def foldNums (g n T z x : M.Num) : NEnv M :=
  fun i=>if i=0 then g else if i=1 then n else if i=2 then T else if i=3 then z else x
def foldStr (W E : M.Str) : SEnv M := fun i=>if i=0 then W else E

def foldAndFormula : Formula :=
  let u:=free 0; let g:=free 1; let n:=free 2; let T:=free 3; let z:=free 4; let x:=free 5
  (iff (onlyW (readAccP g n T z x u)) (all u fun v=>imp (lt v u)
    (imp (bit (pairE (pairE z v) x) 1) (onlyW (checkpointValueP g n T z v))))) 0
def foldOrFormula : Formula :=
  let u:=free 0; let g:=free 1; let n:=free 2; let T:=free 3; let z:=free 4; let x:=free 5
  (iff (onlyW (readAccP g n T z x u)) (existsN u fun v=>and (lt v u)
    (and (bit (pairE (pairE z v) x) 1) (onlyW (checkpointValueP g n T z v))))) 0

def Selected (M : Model) (E : M.Str) (z x v : M.Num) : Prop :=
  M.bit (pairM M (pairM M z v) x) E

def AndPrefix (M : Model) (g n T : M.Num) (W E : M.Str) (z x u : M.Num) : Prop :=
  ∀ v,strict M v u→Selected M E z x v→checkpointValue M g n T W z v
def OrPrefix (M : Model) (g n T : M.Num) (W E : M.Str) (z x u : M.Num) : Prop :=
  ∃ v,strict M v u ∧ Selected M E z x v ∧ checkpointValue M g n T W z v

theorem foldAnd_sem (M : Model) (g n T z x u : M.Num) (W E : M.Str) :
    Eval M (push u (foldNums g n T z x)) (foldStr W E) foldAndFormula ↔
      (readAcc M g n T W z x u ↔ AndPrefix M g n T W E z x u) := by
  simp only [foldAndFormula,iff,PaperI.NativeFormula.and,imp,all,lt,bit,Eval,eval_onlyW,
    readAcc_sem,checkpointValue_sem,free,pairE,pairT_model,evalTerm,push,foldNums,foldStr,
    Nat.one_ne_zero,if_true,if_false,Selected,AndPrefix]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun h v hv he=>a h v hv.1 hv he,fun h=>b (fun v _ hv he=>h v hv he)⟩
  · intro h
    exact ⟨fun ha v _ hv he=>h.mp ha v hv he,fun hb=>h.mpr (fun v hv he=>hb v hv.1 hv he)⟩

theorem foldOr_sem (M : Model) (g n T z x u : M.Num) (W E : M.Str) :
    Eval M (push u (foldNums g n T z x)) (foldStr W E) foldOrFormula ↔
      (readAcc M g n T W z x u ↔ OrPrefix M g n T W E z x u) := by
  simp only [foldOrFormula,iff,PaperI.NativeFormula.and,imp,existsN,lt,bit,Eval,eval_onlyW,
    readAcc_sem,checkpointValue_sem,free,pairE,pairT_model,evalTerm,push,foldNums,foldStr,
    Nat.one_ne_zero,if_true,if_false,Selected,OrPrefix]
  constructor
  · rintro ⟨a,b⟩
    exact ⟨fun h=>by obtain ⟨v,_,hv,he,hc⟩:=a h;exact ⟨v,hv,he,hc⟩,
      fun ⟨v,hv,he,hc⟩=>b ⟨v,hv.1,hv,he,hc⟩⟩
  · intro h
    exact ⟨fun ha=>by obtain ⟨v,hv,he,hc⟩:=h.mp ha;exact ⟨v,hv.1,hv,he,hc⟩,
      fun ⟨v,_,hv,he,hc⟩=>h.mpr ⟨v,hv,he,hc⟩⟩

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem below_suc_cut (v u : M.Num) : strict M v (suc M u) ↔ strict M v u ∨ v=u := by
  constructor
  · intro h
    have hle: M.le v u := (F.B11 _ _).mpr h
    by_cases he:v=u
    · exact Or.inr he
    · exact Or.inl ⟨hle,he⟩
  · rintro (h|rfl)
    · exact (F.B11 _ _).mp h.1
    · exact (F.B11 _ _).mp (le_refl F _)

theorem andPrefix_suc (g n T : M.Num) (W E : M.Str) (z x u : M.Num) :
    AndPrefix M g n T W E z x (suc M u) ↔
      AndPrefix M g n T W E z x u ∧ (Selected M E z x u→checkpointValue M g n T W z u) := by
  constructor
  · intro h
    exact ⟨fun v hv he=>h v ((below_suc_cut F HV s _ _).mpr (Or.inl hv)) he,
      fun he=>h u ((below_suc_cut F HV s _ _).mpr (Or.inr rfl)) he⟩
  · rintro ⟨h0,h1⟩ v hv he
    rcases (below_suc_cut F HV s _ _).mp hv with hv'|rfl
    · exact h0 v hv' he
    · exact h1 he

theorem orPrefix_suc (g n T : M.Num) (W E : M.Str) (z x u : M.Num) :
    OrPrefix M g n T W E z x (suc M u) ↔
      OrPrefix M g n T W E z x u ∨ (Selected M E z x u ∧ checkpointValue M g n T W z u) := by
  constructor
  · rintro ⟨v,hv,he,hc⟩
    rcases (below_suc_cut F HV s _ _).mp hv with hv'|rfl
    · exact Or.inl ⟨v,hv',he,hc⟩
    · exact Or.inr ⟨he,hc⟩
  · rintro (⟨v,hv,he,hc⟩|⟨he,hc⟩)
    · exact ⟨v,(below_suc_cut F HV s _ _).mpr (Or.inl hv),he,hc⟩
    · exact ⟨u,(below_suc_cut F HV s _ _).mpr (Or.inr rfl),he,hc⟩

/-- Arbitrary-model actual accumulator induction. The only local execution premise
    is exactly the actual read command accumulation recurrence. -/
theorem and_fold (g n T : M.Num) (W E : M.Str) (z x : M.Num)
    (h0 : readAcc M g n T W z x M.zero)
    (hstep : ∀ u,strict M u g→(readAcc M g n T W z x (suc M u) ↔
      readAcc M g n T W z x u ∧ (Selected M E z x u→checkpointValue M g n T W z u))) :
    readAcc M g n T W z x g ↔ AndPrefix M g n T W E z x g := by
  apply (foldAnd_sem M g n T z x g W E).mp
  apply bounded_induction F HV foldAndFormula (foldNums g n T z x) (foldStr W E) g
  · apply (foldAnd_sem M g n T z x M.zero W E).mpr
    refine ⟨fun _ v hv _=>False.elim (hv.2 (F.B7 _ _ hv.1 (F.B9 _))),fun _=>h0⟩
  · intro u hu ih
    apply (foldAnd_sem M g n T z x (suc M u) W E).mpr
    rw [hstep u hu,andPrefix_suc F HV s,(foldAnd_sem M g n T z x u W E).mp ih]

theorem or_fold (g n T : M.Num) (W E : M.Str) (z x : M.Num)
    (h0 : ¬readAcc M g n T W z x M.zero)
    (hstep : ∀ u,strict M u g→(readAcc M g n T W z x (suc M u) ↔
      readAcc M g n T W z x u ∨ (Selected M E z x u ∧ checkpointValue M g n T W z u))) :
    readAcc M g n T W z x g ↔ OrPrefix M g n T W E z x g := by
  apply (foldOr_sem M g n T z x g W E).mp
  apply bounded_induction F HV foldOrFormula (foldNums g n T z x) (foldStr W E) g
  · apply (foldOr_sem M g n T z x M.zero W E).mpr
    refine ⟨fun h=>False.elim (h0 h),?_⟩
    rintro ⟨v,hv,_,_⟩
    exact False.elim (hv.2 (F.B7 _ _ hv.1 (F.B9 _)))
  · intro u hu ih
    apply (foldOr_sem M g n T z x (suc M u) W E).mpr
    rw [hstep u hu,orPrefix_suc F HV s,(foldOr_sem M g n T z x u W E).mp ih]

#print axioms eval_onlyW
#print axioms foldAnd_sem
#print axioms foldOr_sem
#print axioms below_suc_cut
#print axioms andPrefix_suc
#print axioms orPrefix_suc
#print axioms and_fold
#print axioms or_fold
end ATGPaperIIIInterpreterSchedule
