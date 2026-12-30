import PaperIRawFirstTerminal
import PaperIIPCMNativeCert
import PaperIIConventionalNPBridge

namespace A2910
open PaperI.Native PaperI.TerminalFormula ATG.PaperII PCMNativeCert

/-- Not totality of the original code: literal deterministic simulation
for exactly B physical steps, with malformed and timeout as NONE. -/
def capEval (E F : Word) (B : Nat) : Option Bool := do
  let C ← parseMarked .decision E
  let raw ← unmark F
  let last := PCMCutoff.iter (step .decision (some C) raw)
     (initial .decision (some C) B) B
  if last.state = C.q then some true else
  if last.state = C.q+1 then some false else none

theorem capEval_of_decision {E F : Word} {c : Cert} {v : Bool} {B : Nat}
    (hc : decision E F c=some v) (hcap : tau c≤B) :
    capEval E F B=some v := by
  obtain ⟨C,raw,Z,hE,hF,hZ,_,_,hs⟩ := decision_sound hc
  let run := step .decision (some C) raw
  let init := initial .decision (some C) B
  let Y := makeChain run init B
  have hy : RowsSem .decision (some C) raw B Y :=
    ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  have ht := common_state hE hZ.1 hy hcap (i:=tau c) le_rfl
  have hi : (Y.getD (tau c) init).state = (PCMCutoff.iter run init (tau c)).state := by
    unfold Y
    rw [ATG.PaperII.Loader.makeChain_getD_at _ _ _ _ _ hcap,←PCMCutoff.iter_chain]
  change (Z.getD (tau c) (initial .decision (some C) (tau c))).state=
    (Y.getD (tau c) init).state at ht
  rw [hi] at ht
  have hv : (PCMCutoff.iter run init (tau c)).state=(if v then C.q else C.q+1) := ht.symm.trans hs
  have hterm : C.q≤(PCMCutoff.iter run init (tau c)).state := by rw [hv]; cases v <;> simp
  have hfreeze (n : Nat) : PCMCutoff.iter run (PCMCutoff.iter run init (tau c)) n =
        PCMCutoff.iter run init (tau c) := by
    induction n with
    | zero=>rfl
    | succ n ih =>
      rw [PCMCutoff.iter,ih]
      exact terminal_frozen hterm
  have hend : PCMCutoff.iter run init B=PCMCutoff.iter run init (tau c) := by
    conv_lhs => rw [show B=tau c+(B-tau c) by omega,PCMCutoff.iter_add,hfreeze]
  unfold capEval
  simp only [hE,hF,Bind.bind,Option.bind]
  change (if (PCMCutoff.iter run init B).state=C.q then some true else
      if (PCMCutoff.iter run init B).state=C.q+1 then some false else none)=some v
  rw [hend,hv]
  cases v <;> simp

/-- Constraint on actual marked SAT witness size, exact physical encoding. -/
theorem marked_witness_bound (F a : Word)
    (h : RawParser.verify (mark F) (mark a)=true) : (mark a).length≤(mark F).length := by
  have hb : a.length≤F.length := ATG.PaperII.ConventionalNPBridge.verify_bound F a h
  simpa [mark] using Nat.succ_le_succ hb

/-- Finite transpose, valid without any uniform enumeration of counterexamples.
A local record exists for some candidate on EVERY independently chosen row,
therefore one candidate has a record on ALL local challenges. -/
theorem finite_transpose {q : Nat} {X Z : Type}
    (Q : Fin q → X → Z → Prop)
    (h : ∀xs : Fin q → X, ∃i z, Q i (xs i) z) :
    ∃i : Fin q, ∀ x, ∃ z, Q i x z := by
  classical
  by_contra! hn
  choose xs hxs using hn
  obtain ⟨i,z,hz⟩ := h xs
  exact hxs i z hz

/-- Apply the actual replay identity to a finite candidate roster. The
selection of a good code can be nonconstructive. The evaluation is not. -/
theorem roster_cap {q B : Nat} (E : Fin q → Word)
    (S : Word → Word → Bool → Prop)
    (h : ∀xs : Fin q → (Word × Word), ∃i, ∃ c : Cert, ∃ v : Bool,
      tau c≤B ∧ decision (E i) (xs i).1 c=some v ∧ S (xs i).1 (xs i).2 v) :
    ∃i : Fin q, ∀F w, ∃v, capEval (E i) F B=some v ∧ S F w v := by
  have h' : ∀xs : Fin q → Word × Word, ∃ i v,
      capEval (E i) (xs i).1 B=some v ∧ S (xs i).1 (xs i).2 v := by
    intro xs
    obtain ⟨i,c,v,hb,hd,hs⟩ := h xs
    exact ⟨i,v,capEval_of_decision hd hb,hs⟩
  obtain ⟨i,hi⟩ := finite_transpose
    (fun i (x : Word × Word) v => capEval (E i) x.1 B=some v ∧ S x.1 x.2 v) h'
  exact ⟨i,fun F w => hi (F,w)⟩

#print axioms capEval_of_decision
#print axioms marked_witness_bound
#print axioms finite_transpose
#print axioms roster_cap
end A2910
