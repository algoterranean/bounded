import PaperIIDynamicAmortized
/-! Finite standard-source adequacy. A source representative is an
actual legal native two-tape search program plus its proved uniform
polynomial stopping bound. Its word is the actual output at the first
terminal. No unrelated arbitrary FP class is identified with this
represented class without a compiler theorem. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.SourceModel
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer
abbrev Bits := PaperI.Native.Bits

def firstTerminal (f : Config→Config) (q : Nat) : Config→Nat→Option Nat
  | c,0 => if q≤c.state then some 0 else none
  | c,n+1 => if q≤c.state then some 0 else (firstTerminal f q (f c) n).map (fun t=>t+1)

theorem firstTerminal_exact (f : Config→Config) (q : Nat) (c : Config) (n t : Nat) :
    firstTerminal f q c n=some t ↔ t≤n ∧ q≤(iterate f c t).state ∧
      ∀ j<t,(iterate f c j).state<q := by
  induction n generalizing c t with
  | zero =>
    cases t with
    | zero => simp [firstTerminal,iterate]
    | succ t =>
      unfold firstTerminal
      split <;> simp
  | succ n ih =>
    by_cases h:q≤c.state
    · rw [firstTerminal,if_pos h]
      constructor
      · intro he
        have ht:t=0:= (Option.some.inj he).symm
        subst t
        simp [iterate,h]
      · intro he
        have ht:t=0:=by
          by_cases hn:t=0
          · exact hn
          · have h0:=he.2.2 0 (Nat.pos_of_ne_zero hn)
            change c.state<q at h0
            omega
        subst t
        rfl
    · rw [firstTerminal,if_neg h]
      cases t with
      | zero =>
        constructor
        · intro he
          cases hh:firstTerminal f q (f c) n <;> simp [hh] at he
        · intro he
          exact False.elim (h he.2.1)
      | succ t =>
        have hmap:(firstTerminal f q (f c) n).map (fun t=>t+1)=some (t+1) ↔
            firstTerminal f q (f c) n=some t := by
          cases hh:firstTerminal f q (f c) n <;> simp
        rw [hmap,ih]
        simp only [iterate,←iterate_step f c t] -- actual successor relation
        constructor
        · rintro ⟨ht,hstop,hl⟩
          refine ⟨by omega,hstop,?_⟩
          intro j hj
          cases j with
          | zero => exact Nat.lt_of_not_ge h
          | succ j =>
            rw [iterate,←iterate_step f c j]
            exact hl j (by omega)
        · rintro ⟨ht,hstop,hl⟩
          refine ⟨by omega,hstop,?_⟩
          intro j hj
          have hh:=hl (j+1) (by omega)
          rw [iterate,←iterate_step f c j] at hh
          exact hh

theorem firstTerminal_exists (f : Config→Config) (q : Nat) (c : Config) (n : Nat)
    (h:q≤(iterate f c n).state) : ∃ t,firstTerminal f q c n=some t := by
  induction n generalizing c with
  | zero =>
    have h':q≤c.state:=h
    exact ⟨0,by rw [firstTerminal,if_pos h']⟩
  | succ n ih =>
    by_cases hc:q≤c.state
    · exact ⟨0,by rw [firstTerminal,if_pos hc]⟩
    · have h':q≤(iterate f (f c) n).state:=by rw [iterate_step]; exact h
      obtain ⟨t,ht⟩:=ih (f c) h'
      exact ⟨t+1,by simp [firstTerminal,hc,ht]⟩

/-- Every representative has its own fixed (possibly high) exponent and
constant. The stopping guarantee is about the actual true-origin
source trajectory, not a free label or a presumed output. -/
structure Routine where
  code : Code
  legal : Legal .search code
  coeff : Nat
  degree : Nat
  stops : ∀ x : Bits, let n:=coeff*(x.length+2)^degree
    code.q≤(iterate (step .search (some code) x) (initial .search (some code) n) n).state

def budget (P : Routine) (x : Bits) := P.coeff*(x.length+2)^P.degree
def sourceAt (P : Routine) (x : Bits) (T t : Nat) : Config :=
  iterate (step .search (some P.code) x) (initial .search (some P.code) T) t

def firstTime (P : Routine) (x : Bits) : Nat :=
  (firstTerminal (step .search (some P.code) x) P.code.q
    (initial .search (some P.code) (budget P x)) (budget P x)).getD 0

def value (P : Routine) (x : Bits) : Bits :=
  (sourceAt P x (budget P x) (firstTime P x)).output

theorem firstTime_spec (P : Routine) (x : Bits) :
    firstTime P x≤budget P x ∧
    P.code.q≤(sourceAt P x (budget P x) (firstTime P x)).state ∧
    ∀ j<firstTime P x,(sourceAt P x (budget P x) j).state<P.code.q := by
  obtain ⟨t,ht⟩:=firstTerminal_exists (step .search (some P.code) x) P.code.q
    (initial .search (some P.code) (budget P x)) (budget P x) (P.stops x)
  have he:firstTime P x=t:=by unfold firstTime; rw [ht]; rfl
  rw [he]
  exact (firstTerminal_exact _ _ _ _ _).mp ht

theorem source_horizon (P : Routine) (x : Bits) (T S n : Nat) (hT:n≤T) (hS:n≤S) :
    (sourceAt P x T n).state=(sourceAt P x S n).state ∧
      (sourceAt P x T n).output=(sourceAt P x S n).output := by
  let M:=max T S
  have h1:sourceAt P x M n=pad (sourceAt P x T n) (M-T) := by
    have hh:=pad_iterate .search P.code x T (M-T) n (serialize_exact _ _ P.legal) hT
    have hM:T+(M-T)=M:=by dsimp [M]; omega
    rw [hM] at hh
    exact hh
  have h2:sourceAt P x M n=pad (sourceAt P x S n) (M-S) := by
    have hh:=pad_iterate .search P.code x S (M-S) n (serialize_exact _ _ P.legal) hS
    have hM:S+(M-S)=M:=by dsimp [M]; omega
    rw [hM] at hh
    exact hh
  have he:=h1.symm.trans h2
  have hs:=congrArg Config.state he
  have ho:=congrArg Config.output he
  exact ⟨hs,ho⟩

theorem actual_value (P : Routine) (x : Bits) (T : Nat) (hT:firstTime P x≤T) :
    (sourceAt P x T (firstTime P x)).output=value P x :=
  (source_horizon P x T (budget P x) _ hT (firstTime_spec P x).1).2

theorem actual_stop (P : Routine) (x : Bits) (T : Nat) (hT:firstTime P x≤T) :
    P.code.q≤(sourceAt P x T (firstTime P x)).state := by
  rw [(source_horizon P x T (budget P x) _ hT (firstTime_spec P x).1).1]
  exact (firstTime_spec P x).2.1

theorem actual_live (P : Routine) (x : Bits) (T : Nat) (hT:firstTime P x≤T)
    (j : Nat) (hj:j<firstTime P x) :
    (sourceAt P x T j).state<P.code.q := by
  rw [(source_horizon P x T (budget P x) j (by omega) (Nat.le_trans (by omega) (firstTime_spec P x).1)).1]
  exact (firstTime_spec P x).2.2 j hj

/-- Actual sourceRun for every sufficiently large supplied horizon,
even if the original declared polynomial clock is much larger. -/
theorem actual_sourceRun (P : Routine) (x : Bits) (T : Nat) (hT:firstTime P x≤T) :
    NormalizedSearch.sourceRun P.code x (initial .search (some P.code) T)
      (firstTime P x) (sourceAt P x T (firstTime P x)) := by
  constructor
  · unfold sourceAt; exact (iterate_chain _ _ _).symm
  · intro j hj
    rw [makeChain_getD_at _ _ _ _ _ (by omega : j≤firstTime P x),←iterate_chain]
    exact actual_live P x T hT j hj

theorem value_length (P : Routine) (x : Bits) : (value P x).length≤firstTime P x := by
  have hi:=iterate_inv .search P.code x (budget P x) (firstTime P x) (serialize_exact _ _ P.legal)
  exact hi.2.2.2.2.2.2

#print axioms firstTerminal_exact
#print axioms firstTerminal_exists
#print axioms firstTime_spec
#print axioms source_horizon
#print axioms actual_value
#print axioms actual_stop
#print axioms actual_live
#print axioms actual_sourceRun
#print axioms value_length
end ATG.PaperII.SourceModel
