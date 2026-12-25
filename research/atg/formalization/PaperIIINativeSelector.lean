import PaperIIINativeRuleLookup

namespace ATGPaperIIINativeSelector
set_option linter.unusedSectionVars false
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep

def inCol (M : Model) (q h : M.Num) := M.add (M.add q (nv M 2)) h
def headCol (M : Model) (q n T j h : M.Num) :=
  M.add (headBaseM M q n) (M.add (M.mul j (suc M T)) h)
def cellBaseM (M : Model) (q n T : M.Num) := M.add (headBaseM M q n) (M.mul (nv M 2) (suc M T))
def cellCol (M : Model) (q n T j h : M.Num) :=
  M.add (cellBaseM M q n T) (M.mul (nv M 2) (M.add (M.mul j (suc M T)) h))
def outBaseM (M : Model) (q n T : M.Num) :=
  M.add (cellBaseM M q n T) (M.mul (nv M 4) (suc M T))
def outLenCol (M : Model) (q n T l : M.Num) := M.add (outBaseM M q n T) l
def outBitCol (M : Model) (q n T l : M.Num) :=
  M.add (outBaseM M q n T) (M.add (suc M T) l)
def RowRead (M : Model) (q b n T : M.Num) (W : M.Str) (i c : M.Num) :=
  M.bit (M.add (baseM M q b n T i) c) W

/-- Literal two-bit digit on a relative row coordinate. -/
def PairRead (M : Model) (P : M.Num→Prop) (x a : M.Num) : Prop :=
  (a=M.zero ∧ ¬P x ∧ ¬P (suc M x)) ∨
  (a=M.one ∧ ¬P x ∧ P (suc M x)) ∨
  (a=nv M 2 ∧ P x ∧ ¬P (suc M x))

def Hot (M : Model) (P : M.Num→Prop) (base max v : M.Num) : Prop :=
  M.le v max ∧ ∀ j,M.le j max→(P (M.add base j) ↔ j=v)

def LocalShape (M : Model) (q n T i : M.Num) (P : M.Num→Prop) : Prop :=
  (∃ c,Hot M P M.zero (suc M q) c) ∧
  (∃ h,Hot M P (M.add q (nv M 2)) (suc M n) h) ∧
  (∀ j,strict M j (nv M 2)→
    (∃ h,M.le h i ∧ Hot M P (headCol M q n T j M.zero) T h) ∧
      (∀ x,M.le x T→∃ a,M.le a (nv M 2) ∧ PairRead M P (cellCol M q n T j x) a)) ∧
  (∃ l,M.le l i ∧ Hot M P (outBaseM M q n T) T l ∧
    ∀ j,M.le j T→M.le l j→¬P (outBitCol M q n T j))

structure Selector (M : Model) where
  c : M.Num
  h : M.Num
  h0 : M.Num
  h1 : M.Num
  l : M.Num
  insym : M.Num
  d0 : M.Num
  d1 : M.Num

def Selected (M : Model) (q n T i : M.Num) (F : M.Str) (P : M.Num→Prop) (S : Selector M) : Prop :=
  M.le S.c (suc M q) ∧ P S.c ∧
  M.le S.h (suc M n) ∧ P (inCol M q S.h) ∧
  M.le S.h0 i ∧ M.le S.h0 T ∧ P (headCol M q n T M.zero S.h0) ∧
  M.le S.h1 i ∧ M.le S.h1 T ∧ P (headCol M q n T M.one S.h1) ∧
  M.le S.l i ∧ M.le S.l T ∧ P (outLenCol M q n T S.l) ∧
  symbolM M n F S.h S.insym ∧ M.le S.insym (nv M 3) ∧
  M.le S.d0 (nv M 2) ∧ PairRead M P (cellCol M q n T M.zero S.h0) S.d0 ∧
  M.le S.d1 (nv M 2) ∧ PairRead M P (cellCol M q n T M.one S.h1) S.d1

variable {M : Model} (BF : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include BF HV s

theorem symbol_total (n h : M.Num) (F : M.Str) (hh : M.le h (suc M n)) :
    ∃ a,M.le a (nv M 3) ∧ symbolM M n F h a := by
  classical
  by_cases hz:h=M.zero
  · subst h; exact ⟨M.zero,BF.B9 _,Or.inl ⟨rfl,rfl⟩⟩
  by_cases he:h=suc M n
  · exact ⟨nv M 3,le_refl BF _,Or.inr (Or.inl ⟨he,rfl⟩)⟩
  obtain ⟨j,_,hj⟩ := BF.B12 h hz
  have hlt : strict M j n := ⟨le_of_suc_le_suc BF _ _ (hj.symm ▸ hh),fun he'=>he (hj.symm.trans (congrArg (suc M) he'))⟩
  by_cases hb:M.bit j F
  · exact ⟨nv M 2,nv_le BF 2 3 (by decide),Or.inr (Or.inr ⟨j,hlt.1,hlt,hj.symm,Or.inr ⟨hb,rfl⟩⟩)⟩
  · exact ⟨M.one,by rw [← nv_one BF HV s]; exact nv_le BF 1 3 (by decide),
      Or.inr (Or.inr ⟨j,hlt.1,hlt,hj.symm,Or.inl ⟨hb,rfl⟩⟩)⟩

theorem symbol_unique (n h a b : M.Num) (F : M.Str) (ha : symbolM M n F h a)
    (hb : symbolM M n F h b) : a=b := by
  rcases ha with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨j,_,hj,rfl,hA⟩
  · exact (symbol_left M BF n F b hb).symm
  · rcases hb with ⟨h,_⟩|⟨_,h⟩|⟨i,_,hi,h,_⟩
    · exact False.elim (BF.B1 _ h)
    · exact h.symm
    · exact False.elim (hi.2 (BF.B2 _ _ h.symm))
  · have hB := symbol_data M BF n j F b hj hb
    rcases hA with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases hB with ⟨h',rfl⟩|⟨h',rfl⟩ <;> simp_all

omit HV s in
theorem pairRead_unique (P : M.Num→Prop) (x a b : M.Num) (ha : PairRead M P x a)
    (hb : PairRead M P x b) : a=b := by
  rcases ha with ⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩|⟨rfl,h0,h1⟩ <;>
    rcases hb with ⟨rfl,h0',h1'⟩|⟨rfl,h0',h1'⟩|⟨rfl,h0',h1'⟩ <;> simp_all

theorem hot_eq (P : M.Num→Prop) (base max v a : M.Num) (h : Hot M P base max v)
    (ha : M.le a max) (hbit : P (M.add base a)) : a=v := (h.2 a ha).mp hbit

theorem head_add (q n T j h : M.Num) :
    M.add (headCol M q n T j M.zero) h=headCol M q n T j h := by
  unfold headCol
  rw [BF.B3,add_assoc BF HV s]

theorem selected_exists (q n T i : M.Num) (F : M.Str) (P : M.Num→Prop)
    (H : LocalShape M q n T i P) : ∃ S,Selected M q n T i F P S := by
  obtain ⟨⟨c,hc⟩,⟨h,hh⟩,hw,⟨l,hl,hL,_⟩⟩ := H
  have hz : strict M M.zero (nv M 2) := nv_strict BF 0 2 (by decide)
  have ho : strict M M.one (nv M 2) := by rw [← nv_one BF HV s]; exact nv_strict BF 1 2 (by decide)
  obtain ⟨⟨h0,h0i,h0h⟩,hd0⟩ := hw M.zero hz
  obtain ⟨⟨h1,h1i,h1h⟩,hd1⟩ := hw M.one ho
  obtain ⟨d0,hd0b,hd0r⟩ := hd0 h0 h0h.1
  obtain ⟨d1,hd1b,hd1r⟩ := hd1 h1 h1h.1
  obtain ⟨a,hab,ha⟩ := symbol_total BF HV s n h F hh.1
  have hC := (hc.2 c hc.1).mpr rfl
  rw [zero_add BF HV s] at hC
  have hH := (hh.2 h hh.1).mpr rfl
  have hH0 := (h0h.2 h0 h0h.1).mpr rfl
  rw [head_add BF HV s] at hH0
  have hH1 := (h1h.2 h1 h1h.1).mpr rfl
  rw [head_add BF HV s] at hH1
  exact ⟨⟨c,h,h0,h1,l,a,d0,d1⟩,hc.1,hC,hh.1,hH,h0i,h0h.1,hH0,h1i,h1h.1,hH1,hl,hL.1,
    (hL.2 l hL.1).mpr rfl,ha,hab,hd0b,hd0r,hd1b,hd1r⟩

theorem selected_unique (q n T i : M.Num) (F : M.Str) (P : M.Num→Prop)
    (H : LocalShape M q n T i P) (A B : Selector M) (HA : Selected M q n T i F P A)
    (HB : Selected M q n T i F P B) : A=B := by
  obtain ⟨⟨c,hc⟩,⟨h,hh⟩,hw,⟨l,hl,hL,_⟩⟩ := H
  have hz : strict M M.zero (nv M 2) := nv_strict BF 0 2 (by decide)
  have ho : strict M M.one (nv M 2) := by rw [← nv_one BF HV s]; exact nv_strict BF 1 2 (by decide)
  obtain ⟨⟨h0,h0i,h0h⟩,_⟩ := hw M.zero hz
  obtain ⟨⟨h1,h1i,h1h⟩,_⟩ := hw M.one ho
  rcases A with ⟨Ac,Ah,A0,A1,Al,Aa,Ad0,Ad1⟩
  rcases B with ⟨Bc,Bh,B0,B1,Bl,Ba,Bd0,Bd1⟩
  obtain ⟨hAc,hAcB,hAh,hAhB,hA0i,hA0,hA0B,hA1i,hA1,hA1B,hAli,hAl,hAlB,hAa,_,_,hAd0,_,hAd1⟩ := HA
  obtain ⟨hBc,hBcB,hBh,hBhB,hB0i,hB0,hB0B,hB1i,hB1,hB1B,hBli,hBl,hBlB,hBa,_,_,hBd0,_,hBd1⟩ := HB
  have hAc' := hot_eq BF HV s _ _ _ _ _ hc hAc (by rw [zero_add BF HV s]; exact hAcB)
  have hBc' := hot_eq BF HV s _ _ _ _ _ hc hBc (by rw [zero_add BF HV s]; exact hBcB)
  have hAh' := hot_eq BF HV s _ _ _ _ _ hh hAh hAhB
  have hBh' := hot_eq BF HV s _ _ _ _ _ hh hBh hBhB
  have hA0' := hot_eq BF HV s _ _ _ _ _ h0h hA0 (by rw [head_add BF HV s]; exact hA0B)
  have hB0' := hot_eq BF HV s _ _ _ _ _ h0h hB0 (by rw [head_add BF HV s]; exact hB0B)
  have hA1' := hot_eq BF HV s _ _ _ _ _ h1h hA1 (by rw [head_add BF HV s]; exact hA1B)
  have hB1' := hot_eq BF HV s _ _ _ _ _ h1h hB1 (by rw [head_add BF HV s]; exact hB1B)
  have hAl' := hot_eq BF HV s _ _ _ _ _ hL hAl hAlB
  have hBl' := hot_eq BF HV s _ _ _ _ _ hL hBl hBlB
  have hec := hAc'.trans hBc'.symm
  have heh := hAh'.trans hBh'.symm
  have he0 := hA0'.trans hB0'.symm
  have he1 := hA1'.trans hB1'.symm
  have hel := hAl'.trans hBl'.symm
  change Ac=Bc at hec
  change Ah=Bh at heh
  change A0=B0 at he0
  change A1=B1 at he1
  change Al=Bl at hel
  subst Bc Bh B0 B1 Bl
  have hea := symbol_unique BF HV s _ _ _ _ F hAa hBa
  have hed0 := pairRead_unique BF _ _ _ _ hAd0 hBd0
  have hed1 := pairRead_unique BF _ _ _ _ hAd1 hBd1
  change Aa=Ba at hea
  change Ad0=Bd0 at hed0
  change Ad1=Bd1 at hed1
  subst Ba Bd0 Bd1
  rfl

end ATGPaperIIINativeSelector
#print axioms ATGPaperIIINativeSelector.symbol_total
#print axioms ATGPaperIIINativeSelector.symbol_unique
#print axioms ATGPaperIIINativeSelector.pairRead_unique
#print axioms ATGPaperIIINativeSelector.hot_eq
#print axioms ATGPaperIIINativeSelector.head_add
#print axioms ATGPaperIIINativeSelector.selected_exists
#print axioms ATGPaperIIINativeSelector.selected_unique
