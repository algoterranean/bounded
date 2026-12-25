import PaperITerminalAmbient
import TwoSortedProof

/-! Original ordinary unary-degree capped clock conjoined with the genuine
first-terminal decision record. No enormous power is a term of the syntax. -/
namespace PaperI.ClockedTerminal
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TransitionProof
open PaperI.TerminalFormula PaperI.TerminalAmbient
noncomputable section

def nc {A : Type} (q b n t d : A) : Nat→A :=
  fun j=>if j=4 then d else nTuple q b n t j
def sc {A : Type} (E W F K : A) : Nat→A :=
  fun j=>if j=3 then K else sTuple E W F j

def csN : NSub := fun j=>if j=0 then .add (.var 2) (.add .one .one)
  else if j=1 then .var 3 else .var 4
def csS : SSub := fun _=>3

def clockedRecord (v : Bool) : Formula :=
  .and (firstRecord v) (.and (.not (.eq (.var 4) .zero)) (subBound csN csS clockFormula))

def ClockedRecord (M : Model) (E F : M.Str) (q b n t d : M.Num)
    (W K : M.Str) (v : Bool) : Prop :=
  Eval M (nc q b n t d) (sc E W F K) (clockedRecord v)

theorem prefix_scope {M : Model} (E F W K : M.Str) (q b n t d : M.Num) (v : Bool) :
    Eval M (nc q b n t d) (sc E W F K) (firstRecord v) ↔
      Record M E F q b n t W v := by
  unfold Record
  apply formula_local _ (firstRecord_scoped v)
  · intro j hj; simp [nc,show j≠4 by omega]
  · intro j hj; simp [sc,show j≠3 by omega]

theorem clocked_standard {q b n t d : Nat} {E F W : Bits} {v : Bool} :
    (∃ K,ClockedRecord listModel E F q b n t d W K v) ↔
    Record listModel E F q b n t W v ∧ 0<d ∧ t≤(n+2)^d := by
  have hs (K : Bits) : Eval listModel (nc q b n t d) (sc E W F K) (subBound csN csS clockFormula) ↔
      checkPackedClock (n+2) t d K=true := by
    rw [eval_subBound]
    have hn : subNEnv listModel (nc q b n t d) (sc E W F K) csN=clockEnv (n+2) t d := by
      funext j
      by_cases h0:j=0 <;> by_cases h1:j=1 <;> simp [subNEnv,csN,nc,nTuple,clockEnv,evalTerm,listModel,h0,h1]
    have hS : subSEnv listModel (sc E W F K) csS=(fun _=>K) := by
      funext j
      simp [subSEnv,csS,sc]
    rw [hn,hS]
    exact clockFormula_checker _ _ _ _
  have hd (K : Bits) : ClockedRecord listModel E F q b n t d W K v ↔
      Record listModel E F q b n t W v ∧ 0<d ∧ checkPackedClock (n+2) t d K=true := by
    unfold ClockedRecord clockedRecord
    simp only [Eval,prefix_scope,hs]
    change (Record listModel E F q b n t W v ∧ d≠0 ∧ _) ↔ _
    simp [Nat.pos_iff_ne_zero]
  have ht (h : Record listModel E F q b n t W v) : 1≤t := by
    obtain ⟨C,raw,R,Z,cs,_,_,_,_,_,_,_,_,hfirst,_⟩ := firstRecord_sound h
    exact hfirst.2.1
  constructor
  · rintro ⟨K,h⟩
    obtain ⟨hr,hdeg,hclk⟩ := (hd K).mp h
    exact ⟨hr,hdeg,packedClock_sound (by omega) (ht hr) hclk⟩
  · rintro ⟨hr,hdeg,hpow⟩
    obtain ⟨K,hK⟩ := packedClock_exists (by omega) (ht hr) hpow
    exact ⟨K,(hd K).mpr ⟨hr,hdeg,hK⟩⟩

/-- This implication of actual certificate semantics is valid in ANY
model, not merely the standard model, and does not assert a new trace. -/
theorem drop_clock {M : Model} {E F W K : M.Str} {q b n t d : M.Num} {v : Bool}
    (h : ClockedRecord M E F q b n t d W K v) : Record M E F q b n t W v :=
  (prefix_scope E F W K q b n t d v).mp h.1

def ClockedVerdict (M : Model) (E F : M.Str) (d : M.Num) (v : Bool) : Prop :=
  ∃ q b n t W K,ClockedRecord M E F q b n t d W K v

theorem clocked_to_clock_free {M : Model} {E F : M.Str} {d : M.Num} {v : Bool}
    (h : ClockedVerdict M E F d v) : Verdict M E F v := by
  obtain ⟨q,b,n,t,W,K,h⟩ := h
  exact ⟨q,b,n,t,W,drop_clock h⟩

theorem genuine_clocked_agrees {M : Model}
    (e : HullEmbedding M ATG.NonstandardStrings.ambient) (hc : e.WitnessClosed)
    {E F : M.Str} {d : M.Num} {v : Bool}
    (h : ClockedVerdict M E F d v) :
    Yes ATG.NonstandardStrings.ambient (e.str E) (e.str F) ↔ v=true :=
  represented_verdict_agrees e hc (clocked_to_clock_free h)

#print axioms prefix_scope
#print axioms clocked_standard
#print axioms drop_clock
#print axioms clocked_to_clock_free
#print axioms genuine_clocked_agrees
end
end PaperI.ClockedTerminal
