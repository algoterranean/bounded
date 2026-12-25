import PaperIIIInterpreterLive
import PaperIIIInterpreterCode

namespace ATGPaperIIIInterpreterRuleStep
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanRank
open ATGPaperIIINativeSelector ATGPaperIIINativeRuleLookup ATGPaperIIINativePlan
open ATGPaperIIINativeCheckerLive ATGPaperIIIInterpreterLive ATGPaperIIIInterpreterCode

/-- The actual fixed row action, with numerical field values from its
    genuine standard finite table. Every physical work cell is accounted for. -/
def RuleStep (M : Model) (q b n T i : M.Num) (F W : M.Str) (a u v : Nat) (row : Row) : Prop :=
  let old:=RowRead M q b n T W i
  let new:=RowRead M q b n T W (suc M i)
  ∃ h,M.le h (suc M n) ∧ old (inCol M q h) ∧ symbolM M n F h (nv M a) ∧
    (∃ h0,M.le h0 T ∧ old (headCol M q n T M.zero h0) ∧ PairRead M old (cellCol M q n T M.zero h0) (nv M u)) ∧
    (∃ h1,M.le h1 T ∧ old (headCol M q n T M.one h1) ∧ PairRead M old (cellCol M q n T M.one h1) (nv M v)) ∧
    new (nv M row.dest) ∧
    (∃ h',M.le h' (suc M n) ∧ new (inCol M q h') ∧ inputMoveM M h h' (nv M (row.actions.getD 2 0)) (suc M n)) ∧
    (∀ j : Nat,j<2→∃ h,M.le h T ∧ old (headCol M q n T (nv M j) h) ∧
      ∃ h',M.le h' T ∧ new (headCol M q n T (nv M j) h') ∧
      Move M h h' (nv M (row.actions.getD (3+j) 0)) ∧
      ∀ x,M.le x T→
        (x=h→PairRead M new (cellCol M q n T (nv M j) x) (nv M (row.actions.getD j 0))) ∧
        (x≠h→(old (cellCol M q n T (nv M j) x) ↔ new (cellCol M q n T (nv M j) x)) ∧
               (old (suc M (cellCol M q n T (nv M j) x)) ↔ new (suc M (cellCol M q n T (nv M j) x))))) ∧
    (∃ l,M.le l T ∧ old (outLenCol M q n T l) ∧ ∃ l',M.le l' T ∧ new (outLenCol M q n T l') ∧
      let act := nv M (row.actions.getD 5 0)
      ((act=M.zero ∧ l'=l) ∨ (act≠M.zero ∧ l'=suc M l ∧
        (new (outBitCol M q n T l) ↔ act=nv M 2))) ∧
      ∀ j,M.le j T→strict M j l→(old (outBitCol M q n T j) ↔ new (outBitCol M q n T j)))

theorem live_fixed_row (M : Model) (HV : Satisfies M V0.Axiom)
    (E0 : Bits) (C : Code) (hp : parseMarked .search E0=some C)
    (E W F : M.Str) (hE : FixedBits M E E0) (hW : RankBits M W C.q)
    (n T i : M.Num) (c : Nat) (hc : c<C.q)
    (H : LiveSem M (nv M C.q) (nv M (width C.q)) n T i (nv M c) E W F) :
    ∃ a u v : Nat,a<4 ∧ u<3 ∧ v<3 ∧
      RuleStep M (nv M C.q) (nv M (width C.q)) n T i F W a u v
        (C.rows.getD (36*c+9*a+3*u+v) (defaultRow C.q)) := by
  let BF:=basic_facts M HV (strings E W F)
  obtain ⟨h,hh,hOld,a,ha,hSym,u,hu,v,hv,h0,h1,hDest,hIn,hWork,hOut⟩:=H
  obtain ⟨A,hA,rfl⟩:=numeral_exhaust BF a 3 ha
  obtain ⟨U,hU,rfl⟩:=numeral_exhaust BF u 2 hu
  obtain ⟨V,hV,rfl⟩:=numeral_exhaust BF v 2 hv
  let row:=C.rows.getD (36*c+9*A+3*U+V) (defaultRow C.q)
  have HR:=fixed_rule_full M HV (strings E W F) E0 C hp E W hE hW c A U V hc (by omega) (by omega) (by omega)
  obtain ⟨d,hd,hD,hRank⟩:=hDest
  have hDest': d=nv M row.dest := (HR.1 d hd).mp hRank
  rw [hDest'] at hD
  obtain ⟨act,hact,hpair,h',hh',hnew,hmv⟩:=hIn
  have hact' : act=nv M (row.actions.getD 2 0) := (HR.2 2 (by decide) act hact).mp hpair
  subst act
  refine ⟨A,U,V,by omega,by omega,by omega,h,hh,hOld,hSym,h0,h1,hD,⟨h',hh',hnew,hmv⟩,?_,?_⟩
  · intro j hj
    obtain ⟨w,hw,hOld,w',hw',hNew,wr,hwr,hpwr,mv,hmv,hpmv,hmove,hcell⟩ :=
      hWork (nv M j) (nv_strict BF _ _ hj)
    have he : wr=nv M (row.actions.getD j 0) := (HR.2 j (by omega) wr hwr).mp hpwr
    have he' : mv=nv M (row.actions.getD (3+j) 0) := by
      apply (HR.2 (3+j) (by omega) mv hmv).mp
      rw [←nv_add BF]
      exact hpmv
    subst wr;subst mv
    exact ⟨w,hw,hOld,w',hw',hNew,hmove,hcell⟩
  · obtain ⟨l,hl,hOld,l',hl',hNew,act,hact,hpair,hOut,hCopy⟩:=hOut
    have he : act=nv M (row.actions.getD 5 0) := (HR.2 5 (by decide) act hact).mp hpair
    subst act
    exact ⟨l,hl,hOld,l',hl',hNew,hOut,hCopy⟩

/-- A B live row is exactly its specified 96-phase control update and
    ordinary work action, certified on the actual supplied W. -/
theorem B_live_row (M : Model) (HV : Satisfies M V0.Axiom)
    (E W F : M.Str) (hE : FixedBits M E BMarked) (hW : RankBits M W Bq)
    (n T i : M.Num) (c : Nat) (hc : c<Bq)
    (H : LiveSem M (nv M Bq) (nv M (width Bq)) n T i (nv M c) E W F) :
    ∃ a u v : Nat,a<4 ∧ u<3 ∧ v<3 ∧
      RuleStep M (nv M Bq) (nv M (width Bq)) n T i F W a u v (BRow c a u v) := by
  obtain ⟨a,u,v,ha,hu,hv,H⟩ := live_fixed_row M HV BMarked BCode BCode_valid E W F hE hW n T i c hc H
  have hEq : BCode.rows.getD (36*c+9*a+3*u+v) (defaultRow BCode.q)=BRow c a u v := by
    simp only [BCode]
    exact BRow_idx c a u v hc ha hu hv
  rw [hEq] at H
  exact ⟨a,u,v,ha,hu,hv,H⟩

end ATGPaperIIIInterpreterRuleStep
#print axioms ATGPaperIIIInterpreterRuleStep.live_fixed_row
#print axioms ATGPaperIIIInterpreterRuleStep.B_live_row
