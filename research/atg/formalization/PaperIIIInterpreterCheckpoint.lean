import PaperIIIInterpreterResource
import PaperIIIInterpreterRuleStep

namespace ATGPaperIIIInterpreterSchedule
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.MonotoneTV0
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIIModEntail ATGPaperIIICNBare ATGPaperIIICNBarePow
open ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector
open ATGPaperIIIInterpreterCode ATGPaperIIIInterpreterGrant
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATG.GuardedResourcePrograms
set_option linter.unusedSimpArgs false
set_option maxHeartbeats 1500000

def checkpointTime (M : Model) (g z : M.Num) :=
  suc M (M.mul (nv M 96) (M.add (M.add g g) (M.mul z (layerSize M g))))
def checkpointTimeE (g z : E) := succ (mul (numeral 96) (add (add g g) (mul z (layerSizeE g))))
def bRowSizeE (n T : E) :=
  add (add (add (add (add (numeral Bq) (numeral 2)) (add n (numeral 2))) (mul (numeral 2) (succ T)))
    (mul (numeral 4) (succ T))) (mul (numeral 2) (succ T))
def bRowBaseE (n T i : E) :=
  add (mul (add (numeral Bq) (numeral 2)) (numeral (width Bq))) (mul i (bRowSizeE n T))
def bCellE (n T j h : E) :=
  add (add (add (add (numeral Bq) (numeral 2)) (add n (numeral 2))) (mul (numeral 2) (succ T)))
    (mul (numeral 2) (add (mul j (succ T)) h))

def roleCodes (j : Nat) : List Nat := [state 0 0 j 0 0,state 0 0 j 0 1,state 0 0 j 1 0,state 0 0 j 1 1]
def checkpointValue (M : Model) (g n T : M.Num) (W : M.Str) (z h : M.Num) : Prop :=
  ∃ j∈[0,1], (∃ c∈roleCodes j,RowRead M (nv M Bq) (nv M (width Bq)) n T W (checkpointTime M g z) (nv M c)) ∧
    RowRead M (nv M Bq) (nv M (width Bq)) n T W (checkpointTime M g z)
      (cellCol M (nv M Bq) n T (nv M j) h)

def checkpointRoleP (j : Nat) (g n T z : E) : P :=
  anyP ((roleCodes j).map fun c=>bit (add (bRowBaseE n T (checkpointTimeE g z)) (numeral c)) 0)
def checkpointValueP (g n T z h : E) : P :=
  let b:=bRowBaseE n T (checkpointTimeE g z)
  or (and (checkpointRoleP 0 g n T z) (bit (add b (bCellE n T (numeral 0) h)) 0))
    (and (checkpointRoleP 1 g n T z) (bit (add b (bCellE n T (numeral 1) h)) 0))

theorem checkpointRead_sem (M : Model) (ss : NEnv M) (W : M.Str) (b : Nat) (g n T z c : E) :
    Eval M ss (fun _=>W) (bit (add (bRowBaseE n T (checkpointTimeE g z)) c) 0 b) ↔
    RowRead M (nv M Bq) (nv M (width Bq))
      (evalTerm M ss (fun _=>W) (n b)) (evalTerm M ss (fun _=>W) (T b)) W
      (checkpointTime M (evalTerm M ss (fun _=>W) (g b)) (evalTerm M ss (fun _=>W) (z b)))
      (evalTerm M ss (fun _=>W) (c b)) := by
  simp only [bit,add,mul,succ,numeral,Eval,evalTerm,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv,bRowBaseE,bRowSizeE,checkpointTimeE,
    RowRead,baseM,rankSizeM,rowSizeM,headBaseM,checkpointTime,layerSizeE,layerSize,layerBands,
    gateSizeE,gateSize,gateBands,ATGPaperIIINativePhysicalLayout.sumM,one,zero,ATGPaperIIIV0Arith.suc]

theorem checkpointCell_sem (M : Model) (ss : NEnv M) (W : M.Str) (b j : Nat) (g n T z h : E) :
    Eval M ss (fun _=>W) (bit (add (bRowBaseE n T (checkpointTimeE g z)) (bCellE n T (numeral j) h)) 0 b) ↔
    RowRead M (nv M Bq) (nv M (width Bq))
      (evalTerm M ss (fun _=>W) (n b)) (evalTerm M ss (fun _=>W) (T b)) W
      (checkpointTime M (evalTerm M ss (fun _=>W) (g b)) (evalTerm M ss (fun _=>W) (z b)))
      (cellCol M (nv M Bq) (evalTerm M ss (fun _=>W) (n b)) (evalTerm M ss (fun _=>W) (T b)) (nv M j)
        (evalTerm M ss (fun _=>W) (h b))) := by
  rw [checkpointRead_sem]
  simp only [bCellE,add,mul,succ,numeral,evalTerm,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv,cellCol,cellBaseM,headBaseM,one,ATGPaperIIIV0Arith.suc]

theorem checkpointRole_sem (M : Model) (ss : NEnv M) (W : M.Str) (b j : Nat) (g n T z : E) :
    Eval M ss (fun _=>W) (checkpointRoleP j g n T z b) ↔
    ∃ c∈roleCodes j,RowRead M (nv M Bq) (nv M (width Bq))
      (evalTerm M ss (fun _=>W) (n b)) (evalTerm M ss (fun _=>W) (T b)) W
      (checkpointTime M (evalTerm M ss (fun _=>W) (g b)) (evalTerm M ss (fun _=>W) (z b))) (nv M c) := by
  unfold checkpointRoleP
  rw [anyP_sem]
  constructor
  · rintro ⟨f,hf,h⟩
    obtain ⟨c,hc,rfl⟩:=List.mem_map.mp hf
    exact ⟨c,hc,by simpa only [numeral,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv] using (checkpointRead_sem M ss W b g n T z (numeral c)).mp h⟩
  · rintro ⟨c,hc,h⟩
    exact ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,(checkpointRead_sem M ss W b g n T z (numeral c)).mpr (by simpa only [numeral,evalNatTerm_generic,ATGPaperIIINativeCheckerLive.numValue_nv] using h)⟩

theorem checkpointValue_sem (M : Model) (ss : NEnv M) (W : M.Str) (b : Nat) (g n T z h : E) :
    Eval M ss (fun _=>W) (checkpointValueP g n T z h b) ↔
    checkpointValue M (evalTerm M ss (fun _=>W) (g b)) (evalTerm M ss (fun _=>W) (n b))
      (evalTerm M ss (fun _=>W) (T b)) W
      (evalTerm M ss (fun _=>W) (z b)) (evalTerm M ss (fun _=>W) (h b)) := by
  unfold checkpointValueP checkpointValue
  change (Eval M ss (fun _=>W) (checkpointRoleP 0 g n T z b) ∧ _ ∨ Eval M ss (fun _=>W) (checkpointRoleP 1 g n T z b) ∧ _) ↔ _
  simp only [checkpointRole_sem,checkpointCell_sem,List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro (⟨h₀,h₁⟩|⟨h₀,h₁⟩)
    · exact ⟨0,Or.inl rfl,h₀,h₁⟩
    · exact ⟨1,Or.inr rfl,h₀,h₁⟩
  · rintro ⟨j,rfl|rfl,h₀,h₁⟩
    · exact Or.inl ⟨h₀,h₁⟩
    · exact Or.inr ⟨h₀,h₁⟩

def checkpointProjection : Formula :=
  let u:=free 0; let g:=free 1; let d:=free 2; let n:=free 3; let T:=free 4
  (existsN d fun z=>existsN g fun h=>and (lt h g)
    (and (eq u (pairE z h)) (checkpointValueP g n T z h))) 0
def projectionNums (u g d n T : M.Num) : NEnv M:=
  fun i=>if i=0 then u else if i=1 then g else if i=2 then d else if i=3 then n else T

theorem projection_sem (M : Model) (u g d n T : M.Num) (W : M.Str) :
    Eval M (projectionNums u g d n T) (fun _=>W) checkpointProjection ↔
      ∃ z,M.le z d ∧ ∃ h,strict M h g ∧ u=pairM M z h ∧ checkpointValue M g n T W z h := by
  simp only [checkpointProjection,existsN,PaperI.NativeFormula.and,lt,eq,free,pairE,Eval,evalTerm,pairT_model,push,
    projectionNums,Nat.one_ne_zero,if_true,if_false,checkpointValue_sem]
  constructor
  · rintro ⟨z,hz,h,_,hh,he,hv⟩
    exact ⟨z,hz,h,hh,he,hv⟩
  · rintro ⟨z,hz,h,hh,he,hv⟩
    exact ⟨z,hz,h,hh.1,hh,he,hv⟩

theorem projection_create (M : Model) (HV : Satisfies M V0.Axiom) (g d n T : M.Num) (W : M.Str) :
    ∃ Y,∀ z,M.le z d→∀ h,strict M h g→
       (M.bit (pairM M z h) Y ↔ checkpointValue M g n T W z h) := by
  let ss : SEnv M:=fun _=>W
  let F:=basic_facts M HV ss
  let ns : NEnv M:=fun i=>if i=0 then g else if i=1 then d else if i=2 then n else T
  obtain ⟨Y,hL,H⟩:=comprehension_of_satisfies M HV checkpointProjection ns ss (suc M (pairM M d g))
  refine ⟨Y,?_⟩
  intro z hz h hh
  have HB:strict M (pairM M z h) (suc M (pairM M d g)):=(F.B11 _ _).mp
    (pairM_mono F HV ss _ _ _ _ hz hh.1)
  have hn : push (pairM M z h) ns=projectionNums (pairM M z h) g d n T := by
    funext i
    cases i with
    | zero=>rfl
    | succ i=>cases i with
      | zero=>rfl
      | succ i=>cases i with
        | zero=>rfl
        | succ i=>cases i <;> rfl
  rw [H _ HB,hn,projection_sem]
  constructor
  · rintro ⟨z',hz',h',hh',he,hv⟩
    obtain ⟨rfl,rfl⟩:=pairM_injective F HV ss _ _ _ _ he
    exact hv
  · intro hv
    exact ⟨z,hz,h,hh,rfl,hv⟩

/-- Precise last executable-invariant obligation for the reverse direction:
    the values at actual B command checkpoints obey the literal MCVP
    initial condition and gate recurrence. This does not assume Y exists. -/
def CheckpointLaws (M : Model) (g d n T : M.Num) (I G E W : M.Str) : Prop :=
  ∀ x,strict M x g→∀ z,strict M z d→
    (checkpointValue M g n T W M.zero x ↔ M.bit x I) ∧
    (checkpointValue M g n T W (suc M z) x ↔
      (M.bit (pairM M (suc M z) x) G ∧
        ∀ u,strict M u g→M.bit (pairM M (pairM M z u) x) E→checkpointValue M g n T W z u) ∨
      (¬M.bit (pairM M (suc M z) x) G ∧
        ∃ u,strict M u g ∧ M.bit (pairM M (pairM M z u) x) E ∧ checkpointValue M g n T W z u))

theorem mcvp_from_checkpoints (M : Model) (HV : Satisfies M V0.Axiom) (g d n T : M.Num)
    (I G E W : M.Str) (H : CheckpointLaws M g d n T I G E W) :
    ∃ Y, MCVPView M g d E G I Y := by
  let F:=basic_facts M HV (fun _=>W)
  obtain ⟨Y,hY⟩:=projection_create M HV g d n T W
  refine ⟨Y,?_⟩
  intro x hx z hz
  obtain ⟨h0,hz'⟩:=H x hx z hz
  refine ⟨(hY M.zero (F.B9 _) x hx).trans h0,?_⟩
  rw [hY _ (suc_le_of_strict F _ _ hz) _ hx,hz']
  constructor
  · rintro (⟨ha,hb⟩|⟨ha,u,hu,he,hv⟩)
    · exact Or.inl ⟨ha,fun u hu he=>(hY z hz.1 u hu).mpr (hb u hu he)⟩
    · exact Or.inr ⟨ha,u,hu,he,(hY z hz.1 u hu).mpr hv⟩
  · rintro (⟨ha,hb⟩|⟨ha,u,hu,he,hv⟩)
    · exact Or.inl ⟨ha,fun u hu he=>(hY z hz.1 u hu).mp (hb u hu he)⟩
    · exact Or.inr ⟨ha,u,hu,he,(hY z hz.1 u hu).mp hv⟩

#print axioms checkpointRole_sem
#print axioms checkpointValue_sem
#print axioms projection_sem
#print axioms projection_create
#print axioms mcvp_from_checkpoints
end ATGPaperIIIInterpreterSchedule
