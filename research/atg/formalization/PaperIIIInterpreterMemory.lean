import PaperIIIInterpreterInstruction
import PaperIIIInterpreterHost

namespace ATGPaperIIIInterpreterMemory
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIINativeSelector ATGPaperIIINativeRuleLookup ATGPaperIIINativePlan
open ATGPaperIIINativeCheckerLive ATGPaperIIIInterpreterLive ATGPaperIIIInterpreterCode
open ATGPaperIIIInterpreterRuleStep ATGPaperIIIInterpreterInstruction
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false

def BRead (M : Model) (n T : M.Num) (W : M.Str) (i : M.Num) :=
  RowRead M (nv M Bq) (nv M (width Bq)) n T W i

def BState (M : Model) (n T : M.Num) (W : M.Str) (i : M.Num) (c : Nat) :=
  BRead M n T W i (nv M c)
def BInput (M : Model) (n T : M.Num) (W : M.Str) (i h : M.Num) :=
  BRead M n T W i (inCol M (nv M Bq) h)
def BHead (M : Model) (n T : M.Num) (W : M.Str) (i : M.Num) (j : Nat) (h : M.Num) :=
  BRead M n T W i (headCol M (nv M Bq) n T (nv M j) h)
def BCell (M : Model) (n T : M.Num) (W : M.Str) (i : M.Num) (j : Nat) (x : M.Num) :=
  PairRead M (BRead M n T W i) (cellCol M (nv M Bq) n T (nv M j) x)
def BCheckpoint (M : Model) (n T : M.Num) (W : M.Str) (i : M.Num) (c : Nat) :=
  BState M n T W i c ∧ BInput M n T W i i

def SameWork (M : Model) (n T : M.Num) (W : M.Str) (i i' : M.Num) : Prop :=
  ∀ j : Nat,j<2→
    (∀ h,M.le h T→(BHead M n T W i j h ↔ BHead M n T W i' j h)) ∧
    (∀ x,M.le x T→∀ a,(BCell M n T W i j x a ↔ BCell M n T W i' j x a))

theorem sameWork_refl (M : Model) (n T : M.Num) (W : M.Str) (i : M.Num) : SameWork M n T W i i := by
  intro j hj;exact ⟨fun _ _=>Iff.rfl,fun _ _ _=>Iff.rfl⟩
theorem sameWork_trans (M : Model) (n T : M.Num) (W : M.Str) (i k l : M.Num)
    (H : SameWork M n T W i k) (G : SameWork M n T W k l) : SameWork M n T W i l := by
  intro j hj
  exact ⟨fun h hh=>(H j hj).1 h hh |>.trans ((G j hj).1 h hh),
    fun x hx a=>(H j hj).2 x hx a |>.trans ((G j hj).2 x hx a)⟩

theorem head_unique (M : Model) (HV : Satisfies M V0.Axiom) (n T i : M.Num) (W : M.Str)
    (S : LocalShape M (nv M Bq) n T i (BRead M n T W i))
    (j : Nat) (hj : j<2) (h h' : M.Num) (hh : M.le h T) (hh' : M.le h' T)
    (H : BHead M n T W i j h) (H' : BHead M n T W i j h') : h=h' := by
  let BF:=basic_facts M HV (fun _=>W)
  obtain ⟨⟨v,_,hv⟩,_⟩:=S.2.2.1 (nv M j) (nv_strict BF _ _ hj)
  have he := hv.2 h hh
  have he' := hv.2 h' hh'
  rw [head_add BF HV (fun _=>W)] at he he'
  exact (he.mp H).trans (he'.mp H').symm

theorem input_unique (M : Model) (HV : Satisfies M V0.Axiom) (n T i : M.Num) (W : M.Str)
    (S : LocalShape M (nv M Bq) n T i (BRead M n T W i))
    (h h' : M.Num) (hh : M.le h (suc M n)) (hh' : M.le h' (suc M n))
    (H : BInput M n T W i h) (H' : BInput M n T W i h') : h=h' := by
  obtain ⟨v,hv⟩:=S.2.1
  exact ((hv.2 h hh).mp H).trans ((hv.2 h' hh').mp H').symm

theorem same_pair_bits (M : Model) (P Q : M.Num→Prop) (x a : M.Num)
    (H : PairRead M P x a) (G : PairRead M Q x a)
    (BF : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M) :
    (P x ↔ Q x) ∧ (P (suc M x) ↔ Q (suc M x)) := by
  obtain ⟨h10,h20,h21⟩ := oneDistinct BF HV s
  rcases H with ⟨ha,h0,h1⟩|⟨ha,h0,h1⟩|⟨ha,h0,h1⟩ <;>
    rcases G with ⟨hb,g0,g1⟩|⟨hb,g0,g1⟩|⟨hb,g0,g1⟩
  all_goals first | (exact False.elim (h10 (ha.symm.trans hb))) | (exact False.elim (h10 (hb.symm.trans ha))) |
    (exact False.elim (h20 (ha.symm.trans hb))) | (exact False.elim (h20 (hb.symm.trans ha))) |
    (exact False.elim (h21 (ha.symm.trans hb))) | (exact False.elim (h21 (hb.symm.trans ha))) |
    tauto

theorem pair_transport (M : Model) (P Q : M.Num→Prop) (x a : M.Num)
    (H : P x ↔ Q x) (G : P (suc M x) ↔ Q (suc M x)) :
    PairRead M P x a ↔ PairRead M Q x a := by unfold PairRead; rw [H,G]

/-- Full physical work-memory preservation across one true native row
    whose fixed actions are scanned-symbol copy and stationary heads. -/
theorem no_work_step (M : Model) (HV : Satisfies M V0.Axiom) (n T i : M.Num) (W F : M.Str)
    (S : LocalShape M (nv M Bq) n T i (BRead M n T W i))
    (S' : LocalShape M (nv M Bq) n T (suc M i) (BRead M n T W (suc M i)))
    (a u v c : Nat)
    (H : RuleStep M (nv M Bq) (nv M (width Bq)) n T i F W a u v ⟨c,[u,v,2,1,1,0]⟩) :
    SameWork M n T W i (suc M i) := by
  let q:=nv M Bq
  let BF:=basic_facts M HV (fun _=>W)
  obtain ⟨h,hh,ho,hs,⟨h0,hh0,H0,R0⟩,⟨h1,hh1,H1,R1⟩,hd,hI,hW,hO⟩:=H
  intro j hj
  obtain ⟨w,hw,hOld,w',hw',hNew,hMove,hCell⟩:=hW j hj
  have hAct : ([u,v,2,1,1,0] : List Nat).getD (3+j) 0=1 := by
    have hj' : j=0∨j=1 := by omega
    rcases hj' with rfl|rfl <;> rfl
  have hStay : w'=w := by
    apply move_unique BF HV (fun _=>W) w (nv M 1) w w' (Or.inr (Or.inl ⟨nv_one BF HV (fun _=>W),rfl⟩))
    rw [hAct] at hMove;exact hMove
  subst w'
  have hScan : BCell M n T W i j w (nv M ([u,v,2,1,1,0].getD j 0)) := by
    have hj' : j=0∨j=1 := by omega
    rcases hj' with rfl|rfl
    · have e := head_unique M HV n T i W S 0 (by decide) w h0 hw hh0 hOld H0
      rw [e]; exact R0
    · have H1' : BHead M n T W i 1 h1 := by
        unfold BHead; rw [nv_one BF HV (fun _=>W)];exact H1
      have e := head_unique M HV n T i W S 1 (by decide) w h1 hw hh1 hOld H1'
      rw [e]
      unfold BCell;rw [nv_one BF HV (fun _=>W)];exact R1
  refine ⟨?_,?_⟩
  · intro h hh
    constructor
    · intro hb
      rw [head_unique M HV n T i W S j hj h w hh hw hb hOld];exact hNew
    · intro hb
      rw [head_unique M HV n T (suc M i) W S' j hj h w hh hw hb hNew];exact hOld
  · intro x hx tr
    by_cases he:x=w
    · subst x
      have hN : BCell M n T W (suc M i) j w (nv M ([u,v,2,1,1,0].getD j 0)) := (hCell w hw).1 rfl
      have hB := same_pair_bits M _ _ _ _ hScan hN BF HV (fun _=>W)
      exact pair_transport M _ _ _ tr hB.1 hB.2
    · have hB := (hCell x hx).2 he
      exact pair_transport M _ _ _ tr hB.1 hB.2

end ATGPaperIIIInterpreterMemory
#print axioms ATGPaperIIIInterpreterMemory.sameWork_refl
#print axioms ATGPaperIIIInterpreterMemory.sameWork_trans
#print axioms ATGPaperIIIInterpreterMemory.head_unique
#print axioms ATGPaperIIIInterpreterMemory.input_unique
#print axioms ATGPaperIIIInterpreterMemory.same_pair_bits
#print axioms ATGPaperIIIInterpreterMemory.pair_transport
#print axioms ATGPaperIIIInterpreterMemory.no_work_step
