import PaperIMFVNativeFinish

/-! Literal fixed-degree clocked MFV terminal proposition. Degree is
forced to the separately fixed ordinary numeral; it is not a per-input
clock or an existentially chosen exponent. The actual quadratic native
solver establishes standard truth for every fixed d≥2, and actual
ordinary TDec nonproof gives both-sided independence. -/
namespace PaperI.MFV
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.StandardV0
open PaperI.Native PaperI.NativeFormula PaperI.ActualDecisionSyntax
open ATGPaperIIIV0Arith ATGPaperIIIModEntail
open PaperI.StandardClocked PaperI.StandardUDec PaperI.AdviceGrant PaperI.PrefixStandard
open ATG.GuardedSubpowerDiagonal PaperI.AdviceTheory
open PaperI.MFV.NativeSolver
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 10000

def FixedMFVTDecI (M : Model) (d : Nat) : Prop :=
  ∃ A : M.Str,∃ e : M.Num,e=nv M d∧M.le M.one e∧ValidDecCodeI M A∧
    ∀ V : M.Str,ValidMFVI M V→
      (ClockedTerminalI M true A V e∧PosMFV M V)∨(ClockedTerminalI M false A V e∧¬PosMFV M V)

def FixedMFVTDec (d : Nat) : FullFormula :=
  .someS (.someN (.and (.bounded (.eq (.var 0) (PaperI.NativeFormula.natTerm d)))
    (.and (.bounded (.le .one (.var 0))) (.and validDecCodeFull
      (.allS (.implies mfvValidFull
        (.or (.and (clockedTerminalFull true) mfvPosFull)
          (.and (clockedTerminalFull false) (.not mfvPosFull)))))))))

theorem FixedMFVTDec_sem (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) :
    Holds M n s (FixedMFVTDec d)↔FixedMFVTDecI M d := by
  unfold FixedMFVTDec FixedMFVTDecI
  simp only [Holds,validDecCodeFull_semI,mfvValidFull_sem,clockedTerminalFull_semI,mfvPosFull_sem,push,Eval,
    ATG.TwoSorted.evalTerm]
  simp [evalNatTerm_generic,nv]

theorem FixedMFVTDec_implies_ordinary (M : Model) (n : NEnv M) (s : SEnv M) (d : Nat) :
    Holds M n s (FixedMFVTDec d)→Holds M n s MFVTDec := by
  rw [FixedMFVTDec_sem,MFVTDec_sem]
  rintro ⟨A,e,he,h1,hA,h⟩
  exact ⟨A,e,h1,hA,h⟩

theorem standard_fixed_mfv (d : Nat) (hd:2≤d) (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s (FixedMFVTDec d) := by
  apply (FixedMFVTDec_sem _ n s d).mpr
  let E:stdCanonical.Str:=⟨nativeWord,by unfold nativeWord;exact marked_canon _⟩
  refine ⟨E,d,?_,by change 1≤d;omega,std_legal_code native_parses,?_⟩
  · exact (std_nvI d).symm
  intro V hV
  obtain ⟨a,ha⟩:=(standard_valid_mfv V).mp hV
  obtain ⟨raw,hr⟩:=validMFV_marked _ _ ha
  have hVr:ValidAt a (mark raw) := by rwa [←hr]
  obtain ⟨t,cs,hf,hv,ht⟩:=actual_native_mfv_first a raw hVr
  have ht':t≤(raw.length+2)^d := ht.trans (Nat.pow_le_pow_right (by omega) hd)
  let b:=heapValue a (mark raw) 1
  have hE:parseMarked .decision E.val=some nativeCode := native_parses
  have hterm:ClockedTerminalI stdCanonical b E V d :=
    (std_clocked_terminal_exact (E:=E) (V:=V) (C:=nativeCode) (raw:=raw) hE hr d b).mpr ⟨t,cs,hf,hv,ht'⟩
  have hp:PosMFV stdCanonical V↔b=true := by
    rw [standard_pos_mfv V a ha,hr]
  by_cases hb:b=true
  · exact Or.inl ⟨by rwa [hb] at hterm, hp.mpr hb⟩
  · have hb0:b=false := Bool.eq_false_iff.mpr hb
    exact Or.inr ⟨by rwa [hb0] at hterm,fun H=>hb (hp.mp H)⟩

theorem fixed_mfv_prime_independent (p q d : Nat) [Fact p.Prime] [Fact q.Prime]
    (hpq:p≠q) (hq:q=2∨q=3) (hd:2≤d) :
    ¬Provable (theory p subpowerGuards) (FixedMFVTDec d)∧
      ¬Provable (theory p subpowerGuards) (.not (FixedMFVTDec d)) := by
  obtain ⟨G,_,hT,_,hnoT⟩:=actual_mfv_subpower_countermodel p q hpq hq
  let n:NEnv (ATG.GuardedAdviceHull.hull G):=fun _=>(ATG.GuardedAdviceHull.hull G).zero
  let s:SEnv (ATG.GuardedAdviceHull.hull G):=fun _=>ATG.GuardedAdviceHull.defaultStr G
  have hn:¬Holds (ATG.GuardedAdviceHull.hull G) n s (FixedMFVTDec d) :=
    fun h=>hnoT n s (FixedMFVTDec_implies_ordinary _ n s d h)
  have hs:=std_satisfies_theory p (Fact.out : Nat.Prime p).pos subpowerGuards
  let ns:NEnv stdCanonical:=fun _=>stdCanonical.zero
  let ss:SEnv stdCanonical:=fun _=>⟨[],Or.inl rfl⟩
  exact ⟨countermodel_nonproof _ hT n s hn,fun h=>theorem_sound h _ hs ns ss (standard_fixed_mfv d hd ns ss)⟩

theorem fixed_mfv_every_prime_independent (p d : Nat) [Fact p.Prime] (hd:2≤d) :
    ¬Provable (theory p subpowerGuards) (FixedMFVTDec d)∧
      ¬Provable (theory p subpowerGuards) (.not (FixedMFVTDec d)) := by
  by_cases hp:p=2
  · letI:Fact (Nat.Prime 3):=⟨by decide⟩
    exact fixed_mfv_prime_independent p 3 d (by omega) (Or.inr rfl) hd
  · letI:Fact (Nat.Prime 2):=⟨by decide⟩
    exact fixed_mfv_prime_independent p 2 d hp (Or.inl rfl) hd

#print axioms FixedMFVTDec_sem
#print axioms FixedMFVTDec_implies_ordinary
#print axioms standard_fixed_mfv
#print axioms fixed_mfv_prime_independent
#print axioms fixed_mfv_every_prime_independent
end
end PaperI.MFV
