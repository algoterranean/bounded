import PaperIILoader
namespace ATG.PaperII.PositiveNativeRecord1276.Standalone
open PaperI.Native ATG.PaperII.Loader
/-! Exact lightweight replay of the actual native state transition and first terminal interface.
The two foundational definitions/proofs below are copied from pinned
PaperIIFairProducer and PaperIISourceModel solely to avoid the heavy
transitive import closure, not changed to use an abstract toy model. -/
def iterate (f : Config→Config) (c : Config) : Nat→Config
  | 0 => c
  | n+1 => f (iterate f c n)

theorem iterate_step (f : Config→Config) (c : Config) (n : Nat) :
    iterate f (f c) n=f (iterate f c n) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [iterate,ih]

theorem iterate_chain (f : Config→Config) (c : Config) (n : Nat) :
    iterate f c n=(makeChain f c n).getD n c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih =>
    rw [iterate,←iterate_step f c n,ih]
    change (makeChain f (f c) n).getD n (f c)=(makeChain f (f c) n).getD n c
    rw [makeChain_getD_at _ _ c _ _ (Nat.le_refl _)]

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

/-- New glue lemma for the exact original native trace, including any
legal code, actual input, arbitrary unary horizon, and cutoff report. -/
theorem first_from_actual_prefix (A:Code) (F:Bits) (B t:Nat) (z:Config)
    (ht:t≤B)
    (hRun:(makeChain (step .decision (some A) F) (initial .decision (some A) B) t).getD t (initial .decision (some A) B)=z)
    (hLive:∀ i<t,((makeChain (step .decision (some A) F) (initial .decision (some A) B) t).getD i (initial .decision (some A) B)).state<A.q)
    (hEnd:A.q≤z.state):
    firstTerminal (step .decision (some A) F) A.q (initial .decision (some A) B) B=some t:=by
  let c:=initial .decision (some A) B
  let G:=step .decision (some A) F
  apply (firstTerminal_exact G A.q c B t).mpr
  refine ⟨ht,?_,?_⟩
  · rw [iterate_chain]
    change A.q≤((makeChain G c t).getD t c).state
    rw [hRun]
    exact hEnd
  · intro i hi
    rw [iterate_chain,←makeChain_getD_at G c c t i (by omega)]
    exact hLive i hi

/-- Real pinned native decision rows: YES, NO, and two-state
one-tick and two-tick trajectories, including timeout and horizon zero. -/
def simple (q dest:Nat):Code :=
  ⟨q,((List.range q).map (fun i=>List.replicate 972
    ⟨if i+1<q then i+1 else dest,[0,0,0,0,0,1,1,1,1,1,1]⟩)).flatten⟩

def test (q dest B:Nat) (F:Bits):Option Nat :=
  let A:=simple q dest
  firstTerminal (step .decision (some A) F) A.q (initial .decision (some A) B) B

#eval test 1 1 0 []
#eval test 1 1 1 []
#eval test 1 2 8 [true,false]
#eval test 2 2 1 [false,true]
#eval test 2 2 2 [false,true]
#eval test 2 3 9 [true,true]
#eval test 3 3 2 []
#eval test 3 4 8 []

example:test 1 1 0 []=none:=by native_decide
example:test 1 1 1 []=some 1:=by native_decide
example:test 1 2 8 [true,false]=some 1:=by native_decide
example:test 2 2 1 [false,true]=none:=by native_decide
example:test 2 2 2 [false,true]=some 2:=by native_decide
example:test 2 3 9 [true,true]=some 2:=by native_decide
example:test 3 3 2 []=none:=by native_decide
example:test 3 4 8 []=some 3:=by native_decide

#print axioms first_from_actual_prefix
end ATG.PaperII.PositiveNativeRecord1276.Standalone
