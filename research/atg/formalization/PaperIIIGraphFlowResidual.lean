import PaperIIIGraphFlowValid
namespace PaperIII.GraphCert
open ATG.TwoSorted ATG.TwoSorted.FullFormula PaperI.NativeFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith PaperI.RelDFA
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

def ResidualValid (M : Model) (m : M.Num) (E A R : M.Str) : Prop :=
  M.le (M.length R) (M.mul m m)∧
  ∀ u w,strict M u m→strict M w m→
    (row M m u w R↔(row M m u w E∧¬row M m u w A)∨row M m w u A)

def FlowMax (M : Model) : Prop :=
  ∀ m s t E,FlowGraphValid M m s t E→
    ∃ v A O I C X Y,FlowValid M m s t v E A O I∧CutValid M m s t v E C X Y

def FlowAug (M : Model) : Prop :=
  ∀ m s t v E A O I,FlowGraphValid M m s t E→FlowValid M m s t v E A O I→
    (∃ R l H,ResidualValid M m E A R∧SimplePath M m s t l R H)∨
    (∃ C X Y,CutValid M m s t v E C X Y)

def residualBitF (m u w : E) (G A : Nat) : P :=
  PaperI.NativeFormula.or (PaperI.NativeFormula.and (atRow m u w G) (PaperI.NativeFormula.not (atRow m u w A)))
    (atRow m w u A)

def residualBitFormula : Formula := residualBitF (free 2) (free 0) (free 1) 0 1 0

def zeroCountBitFormula : Formula := eq (free 1) zero 0

variable {M : Model} (F : BasicFacts M) (B : Satisfies M V0.Axiom) (S : SEnv M)
include F B S

theorem residual_graph (m : M.Num) (E A : M.Str) : ∃ R : M.Str,ResidualValid M m E A R := by
  obtain ⟨R,hL,hRows⟩:=rect_emit F B S m m (fun _=>m) (pairEnv E A) residualBitFormula
  exact ⟨R,hL,fun u w hu hw=>hRows _ _ hu hw⟩

theorem zero_count_table (m : M.Num) (A : M.Str)
    (hA:∀ u w,strict M u m→strict M w m→¬row M m u w A) :
    ∃ C : M.Str,CountTable M m A C false∧CountTable M m A C true∧
      ∀ u,strict M u m→countBit M m u m M.zero C := by
  obtain ⟨C,hL,hRows⟩:=rect_emit F B S (M.mul m (suc M m)) (suc M m) (fun _=>m) S zeroCountBitFormula
  have hEq : ∀ u i a,strict M u m→M.le i m→strict M a (suc M m)→
      (countBit M m u i a C↔a=M.zero) := by
    intro u i a hu hi ha
    exact hRows _ _ (rect_lt_prod F B S _ _ _ _ hu ((F.B11 _ _).mp hi)) ha
  have hT : ∀ incoming,CountTable M m A C incoming := by
    intro incoming
    refine ⟨hL,?_⟩
    intro u hu
    have hz:strict M M.zero (suc M m):=⟨F.B9 _,(F.B1 _).symm⟩
    refine ⟨(hEq _ _ _ hu (F.B9 _) hz).mpr rfl,?_,?_,?_⟩
    · intro i hi
      exact ⟨M.zero,hz,(hEq _ _ _ hu hi hz).mpr rfl,fun a ha hC=>(hEq _ _ _ hu hi ha).mp hC⟩
    · intro i a hi ha hC
      rw [(hEq _ _ _ hu hi ha).mp hC];exact F.B9 _
    · intro i a b hi ha hb hC hD
      have ha0: a=M.zero:=(hEq _ _ _ hu hi.1 ha).mp hC
      have hb0: b=M.zero:=(hEq _ _ _ hu (suc_le_of_strict F _ _ hi) hb).mp hD
      have hN:¬edgeBit M m u i A incoming := by
        cases incoming
        · exact hA _ _ hu hi
        · exact hA _ _ hi hu
      exact ⟨fun h=>False.elim (hN h),fun _=>hb0.trans ha0.symm⟩
  exact ⟨C,hT false,hT true,fun u hu=>(hEq _ _ _ hu (le_refl F _) ⟨F.B9 _,(F.B1 _).symm⟩).mpr rfl⟩

theorem zero_flow {m s t : M.Num} {E : M.Str} (G:FlowGraphValid M m s t E) :
    ∃ A O I,FlowValid M m s t M.zero E A O I∧
      ∀ u w,strict M u m→strict M w m→¬row M m u w A := by
  obtain ⟨A,hL,hBits⟩:=ATGPaperIIIModEntail.comprehension_of_satisfies M B .falsum (fun _=>m) S M.zero
  have hA:∀ u w,strict M u m→strict M w m→¬row M m u w A := by
    intro u w hu hw hR
    have hLt:=strict_le_trans F B S _ _ _ (F.L1 _ _ hR) hL
    exact hLt.2 (F.B7 _ _ hLt.1 (F.B9 _))
  obtain ⟨C,hO,hI,hZero⟩:=zero_count_table F B S m A hA
  refine ⟨A,C,C,⟨le_trans F B S _ _ _ hL (F.B9 _),?_,hO,hI,F.B9 _,hZero _ G.1.1,hZero _ G.1.2.1,?_⟩,hA⟩
  · intro u w hu hw hR
    exact False.elim (hA _ _ hu hw hR)
  · intro u a b hu hs ht ha hb hA' hB'
    exact oneHot_equal ((hO.2 u hu).2.1 _ (le_refl F _)) ((F.B11 _ _).mp ha) ((F.B11 _ _).mp hb) hA' hB'

#print axioms residual_graph
#print axioms zero_count_table
#print axioms zero_flow
end
end PaperIII.GraphCert
