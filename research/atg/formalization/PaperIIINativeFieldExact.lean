import PaperIIINativeRailBound

namespace ATGPaperIIINativeFieldExact
noncomputable section
open scoped Classical
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIINativeSelector ATGPaperIIINativeSelectorDNF
open ATGPaperIIIMCVPDNF ATGPaperIIIMCVPDNFIteration ATGPaperIIINativeSelectorEdge ATGPaperIIINativePlan
open ATGPaperIIINativeFieldFormula ATGPaperIIINativeAllDNF ATGPaperIIINativePhysicalLayout ATGPaperIIINativePhysicalCover
open ATGPaperIIINativeRailBound

def TapeHead (M : Model) (P : Plan M) (t : M.Num) := if t=M.zero then P.h0 else P.h1
def OldHead (M : Model) (S : Selector M) (t : M.Num) := if t=M.zero then S.h0 else S.h1
def Write (M : Model) (P : Plan M) (t : M.Num) := if t=M.zero then P.rule.w0 else P.rule.w1

def CellTruth (M : Model) (k wr : M.Num) : Prop :=
  (k=M.zero ∧ wr=nv M 2) ∨ (k=M.one ∧ wr=M.one)

def FieldChoice (M : Model) (q n T p extra : M.Num) (S : Selector M) (P : Plan M) (f : Field M) : Prop :=
  match f with
  | .state c => Const M extra p (c=P.rule.dest)
  | .input h => Const M extra p (h=P.h)
  | .head t h => Const M extra p (h=TapeHead M P t)
  | .cell t h b => (h=OldHead M S t ∧ Const M extra p (CellTruth M b (Write M P t))) ∨
      (h≠OldHead M S t ∧ Copy M extra (addr M q n T f) p)
  | .outLen l => Const M extra p (l=P.l)
  | .outBit l => (strict M l S.l ∧ Copy M extra (addr M q n T f) p) ∨
      (l=S.l ∧ P.rule.emit≠M.zero ∧ Const M extra p (P.rule.emit=nv M 2)) ∨
      (M.le P.l l ∧ Const M extra p False)

theorem field_choice_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T p extra : M.Num) (S : Selector M) (P : Plan M) (f : Field M) (hf : Well M q n T f) :
    FieldPlan M q n T (addr M q n T f) p extra S P ↔ FieldChoice M q n T p extra S P f := by
  classical
  let BF:=basic_facts M HV s
  have hone : M.one≠M.zero := (oneDistinct BF HV s).1
  have tape (t : M.Num) (ht : M.le t M.one) : t=M.zero ∨ t=M.one := by
    rw [← nv_one BF HV s] at ht
    obtain ⟨k,hk,rfl⟩ := numeral_exhaust BF t 1 ht
    have he : k=0∨k=1 := by omega
    rcases he with rfl|rfl
    · exact Or.inl rfl
    · exact Or.inr (nv_one BF HV s)
  constructor
  · intro H
    rcases H with ⟨hc,h⟩|⟨j,hj,he,h⟩|⟨j,hj,he,h⟩|⟨j,hj,he,h⟩|
      ⟨j,hj,b,hb,he,h⟩|⟨j,hj,b,hb,he,h⟩|⟨j,hj,he,h⟩|⟨j,hj,he,h⟩
    · have he := field_injective BF HV s q n T f (.state (addr M q n T f)) hf hc rfl
      rw [he]; exact h
    · have e := field_injective BF HV s q n T f (.input j) hf hj he
      subst f; exact h
    · have e := field_injective BF HV s q n T f (.head M.zero j) hf ⟨BF.B9 _,hj⟩ he
      subst f; simpa [FieldChoice,TapeHead] using h
    · have e := field_injective BF HV s q n T f (.head M.one j) hf ⟨le_refl BF _,hj⟩ he
      subst f; simpa [FieldChoice,TapeHead,hone] using h
    · have e := field_injective BF HV s q n T f (.cell M.zero j b) hf ⟨BF.B9 _,hj,hb⟩ he
      subst f; simpa [FieldChoice,OldHead,Write,CellTruth] using h
    · have e := field_injective BF HV s q n T f (.cell M.one j b) hf ⟨le_refl BF _,hj,hb⟩ he
      subst f; simpa [FieldChoice,OldHead,Write,CellTruth,hone] using h
    · have e := field_injective BF HV s q n T f (.outLen j) hf hj he
      subst f; exact h
    · have e := field_injective BF HV s q n T f (.outBit j) hf hj he
      subst f; exact h
  · intro h
    cases f with
    | state c=>exact Or.inl ⟨hf,h⟩
    | input j=>exact Or.inr (Or.inl ⟨j,hf,rfl,h⟩)
    | head t j=>
      rcases tape t hf.1 with rfl|rfl
      · exact Or.inr (Or.inr (Or.inl ⟨j,hf.2,rfl,by simpa [FieldChoice,TapeHead] using h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hf.2,rfl,by simpa [FieldChoice,TapeHead,hone] using h⟩)))
    | cell t j b=>
      rcases tape t hf.1 with rfl|rfl
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hf.2.1,b,hf.2.2,rfl,
          by simpa [FieldChoice,OldHead,Write,CellTruth] using h⟩))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hf.2.1,b,hf.2.2,rfl,
          by simpa [FieldChoice,OldHead,Write,CellTruth,hone] using h⟩)))))
    | outLen j=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨j,hf,rfl,h⟩))))))
    | outBit j=>exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨j,hf,rfl,h⟩))))))

def FieldTruth (M : Model) (q n T : M.Num) (S : Selector M) (P : Plan M)
    (Old : M.Num→Prop) (f : Field M) : Prop :=
  match f with
  | .state c=>c=P.rule.dest
  | .input h=>h=P.h
  | .head t h=>h=TapeHead M P t
  | .cell t h b=>if h=OldHead M S t then CellTruth M b (Write M P t) else Old (addr M q n T f)
  | .outLen l=>l=P.l
  | .outBit l=>(strict M l S.l ∧ Old (addr M q n T f)) ∨
      (l=S.l ∧ P.rule.emit=nv M 2)

end
end ATGPaperIIINativeFieldExact
#print axioms ATGPaperIIINativeFieldExact.field_choice_iff
