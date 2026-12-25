import PaperIIINativeShape

namespace ATGPaperIIINativeSelectorDNF
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIINativeSelector

/-- Static part of the descriptor. Only fixed code/input bits and bounded
    numerical comparisons are used here; no old row bits. -/
def StaticSelected (M : Model) (q n T i : M.Num) (F : M.Str) (S : Selector M) : Prop :=
  M.le S.c (suc M q) ∧ M.le S.h (suc M n) ∧
  M.le S.h0 i ∧ M.le S.h0 T ∧ M.le S.h1 i ∧ M.le S.h1 T ∧
  M.le S.l i ∧ M.le S.l T ∧ symbolM M n F S.h S.insym ∧ M.le S.insym (nv M 3) ∧
  M.le S.d0 (nv M 2) ∧ M.le S.d1 (nv M 2)

/-- A signed literal's Boolean label is true exactly for the positive
    old-row bit, false for its negative rail. Five selected one-hot
    coordinates and exactly four physical work-symbol bits are read. -/
def Req (M : Model) (q n T : M.Num) (S : Selector M) (u : M.Num) (b : Prop) : Prop :=
  (u=S.c ∧ b=True) ∨
  (u=inCol M q S.h ∧ b=True) ∨
  (u=headCol M q n T M.zero S.h0 ∧ b=True) ∨
  (u=headCol M q n T M.one S.h1 ∧ b=True) ∨
  (u=outLenCol M q n T S.l ∧ b=True) ∨
  (u=cellCol M q n T M.zero S.h0 ∧ b=(S.d0=nv M 2)) ∨
  (u=suc M (cellCol M q n T M.zero S.h0) ∧ b=(S.d0=M.one)) ∨
  (u=cellCol M q n T M.one S.h1 ∧ b=(S.d1=nv M 2)) ∨
  (u=suc M (cellCol M q n T M.one S.h1) ∧ b=(S.d1=M.one))

theorem digit_pair_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (P : M.Num→Prop) (x d : M.Num) (hd : M.le d (nv M 2)) :
    PairRead M P x d ↔ ((P x ↔ d=nv M 2) ∧ (P (suc M x) ↔ d=M.one)) := by
  let BF:=basic_facts M HV s
  obtain ⟨a,ha,rfl⟩ := numeral_exhaust BF d 2 hd
  have h : a=0 ∨ a=1 ∨ a=2 := by omega
  rcases h with rfl|rfl|rfl
  · have h02 := nv_ne BF 0 2 (by decide)
    have h01 : nv M 0≠M.one := by rw [← nv_one BF HV s]; exact nv_ne BF 0 1 (by decide)
    have h02' : M.zero≠nv M 2 := h02
    have h01' : M.zero≠M.one := h01
    simp [PairRead,h02',h01',show nv M 0=M.zero from rfl]
  · have h10 := nv_ne BF 1 0 (by decide)
    have h12 := nv_ne BF 1 2 (by decide)
    have h10' : M.one≠M.zero := by rw [← nv_one BF HV s]; exact h10
    have h12' : M.one≠nv M 2 := (nv_one BF HV s) ▸ h12
    simp [PairRead,nv_one BF HV s,h10',h12']
  · have h20 := nv_ne BF 2 0 (by decide)
    have h21 : nv M 2≠M.one := by rw [← nv_one BF HV s]; exact nv_ne BF 2 1 (by decide)
    have h20' : nv M 2≠M.zero := h20
    simp [PairRead,h20',h21]

theorem selected_dnf (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (q n T i : M.Num) (F : M.Str) (S : Selector M) (P : M.Num→Prop) :
    Selected M q n T i F P S ↔ StaticSelected M q n T i F S ∧
      ∀ u b,Req M q n T S u b→(P u ↔ b) := by
  unfold Selected StaticSelected
  constructor
  · rintro ⟨hc,hcB,hh,hhB,h0i,h0T,h0B,h1i,h1T,h1B,hli,hlT,hlB,hs,hsa,hd0,hD0,hd1,hD1⟩
    obtain ⟨h0a,h0b⟩ := (digit_pair_iff M HV s P _ _ hd0).mp hD0
    obtain ⟨h1a,h1b⟩ := (digit_pair_iff M HV s P _ _ hd1).mp hD1
    refine ⟨⟨hc,hh,h0i,h0T,h1i,h1T,hli,hlT,hs,hsa,hd0,hd1⟩,?_⟩
    intro u b h
    rcases h with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|
      ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · simp [hcB]
    · simp [hhB]
    · simp [h0B]
    · simp [h1B]
    · simp [hlB]
    · exact h0a
    · exact h0b
    · exact h1a
    · exact h1b
  · rintro ⟨⟨hc,hh,h0i,h0T,h1i,h1T,hli,hlT,hs,hsa,hd0,hd1⟩,H⟩
    refine ⟨hc,?_,hh,?_,h0i,h0T,?_,h1i,h1T,?_,hli,hlT,?_,hs,hsa,hd0,?_,hd1,?_⟩
    · exact (H _ True (Or.inl ⟨rfl,rfl⟩)).mpr trivial
    · exact (H _ True (Or.inr (Or.inl ⟨rfl,rfl⟩))).mpr trivial
    · exact (H _ True (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))).mpr trivial
    · exact (H _ True (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩))))).mpr trivial
    · exact (H _ True (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))).mpr trivial
    · apply (digit_pair_iff M HV s P _ _ hd0).mpr
      exact ⟨H _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))),
        H _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))⟩
    · apply (digit_pair_iff M HV s P _ _ hd1).mpr
      exact ⟨H _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,rfl⟩)))))))),
        H _ _ (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,rfl⟩))))))))⟩

/-- Genuine old-row selection, now as a static bounded descriptor plus
    a conjunction of nine signed physical-row literals. -/
theorem selected_dnf_exists_unique (M : Model) (HV : Satisfies M V0.Axiom)
    (s : SEnv M) (q n T i : M.Num) (F : M.Str) (P : M.Num→Prop)
    (H : LocalShape M q n T i P) :
    ∃ S,(StaticSelected M q n T i F S ∧ ∀ u b,Req M q n T S u b→(P u ↔ b)) ∧
      ∀ S',StaticSelected M q n T i F S'→
        (∀ u b,Req M q n T S' u b→(P u ↔ b))→S'=S := by
  let BF:=basic_facts M HV s
  obtain ⟨S,hS⟩ := selected_exists BF HV s q n T i F P H
  refine ⟨S,(selected_dnf M HV s q n T i F S P).mp hS,?_⟩
  intro S' hS' hReq
  exact selected_unique BF HV s q n T i F P H S' S
    ((selected_dnf M HV s q n T i F S' P).mpr ⟨hS',hReq⟩) hS

end ATGPaperIIINativeSelectorDNF
#print axioms ATGPaperIIINativeSelectorDNF.digit_pair_iff
#print axioms ATGPaperIIINativeSelectorDNF.selected_dnf
#print axioms ATGPaperIIINativeSelectorDNF.selected_dnf_exists_unique
