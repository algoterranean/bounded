import PaperIISourceOutputTransform
/-! Lift the actual postcomposition to total ordinary native search
routines with a fixed explicit enlarged polynomial stopping bound.
The same first-terminal source trajectory is simulated at the new
physical horizon; no output or history is guessed. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.SourceOutputRoutine
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FairProducer ATG.PaperII.SourceModel
open ATG.PaperII.SourceOutputTransform
abbrev Bits := PaperI.Native.Bits

theorem nonempty {C:Code} (hc:Legal .search C) : C.rows.isEmpty=false := by
  apply List.isEmpty_eq_false_iff.mpr
  intro h
  have hh:=hc.2.1
  rw [h] at hh
  have hp:=hc.1
  simp [search_scans] at hh
  omega

theorem origin (D : Filter) (C : Code) (hc:Legal .search C) (T : Nat) :
    initial .search (some (code D C)) T=embed D C (initial .search (some C) T) := by
  simp [initial,nonempty hc,nonempty (code_legal D C hc),embed,st,scan]

theorem run_prefix (D : Filter) (P : Routine) (x : Bits) (T i : Nat) (hT:firstTime P x≤T)
    (hi:i≤firstTime P x) :
    iterate (step .search (some (code D P.code)) x) (initial .search (some (code D P.code)) T) i=
      embed D P.code (sourceAt P x T i) := by
  induction i with
  | zero=>exact origin D P.code P.legal T
  | succ i ih=>
    rw [iterate,ih (by omega)]
    have h:=actual_live P x T hT i (by omega)
    have hv:=iterate_inv .search P.code x T i (serialize_exact .search P.code P.legal)
    exact live_step D P.code x _ P.legal h (inv_scanned hv)

theorem flush_at (D : Filter) (P : Routine) (x : Bits) (T : Nat) (hT:firstTime P x≤T) :
    let c:=iterate (step .search (some (code D P.code)) x)
      (initial .search (some (code D P.code)) T) (firstTime P x+1)
    c.state=(code D P.code).q ∧ c.output=finish D (value P x) := by
  dsimp only
  rw [iterate,run_prefix D P x T _ hT (by omega)]
  have hs:=actual_stop P x T hT
  have hv:=iterate_inv .search P.code x T (firstTime P x) (serialize_exact .search P.code P.legal)
  have hh:=flush_step D P.code x _ hs (inv_scanned hv)
  rw [actual_value P x T hT] at hh
  exact hh

theorem frozen_iter (C : Code) (x : Bits) (c : Config) (t n : Nat)
    (ht:C.q≤(iterate (step .search (some C) x) c t).state) :
    iterate (step .search (some C) x) c (t+n)=iterate (step .search (some C) x) c t := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    rw [show t+(n+1)=t+n+1 by omega,iterate,ih,terminal_frozen ht]

def newBudget (P : Routine) (x : Bits) := (P.coeff+1)*(x.length+2)^P.degree

theorem room (P : Routine) (x : Bits) : firstTime P x+1≤newBudget P x := by
  have hh:1≤(x.length+2)^P.degree:=by exact Nat.one_le_pow _ _ (by omega)
  have ht: firstTime P x≤P.coeff*(x.length+2)^P.degree:=(firstTime_spec P x).1
  unfold newBudget
  rw [Nat.add_mul,Nat.one_mul]
  omega

def compiled (D : Filter) (P : Routine) : Routine where
  code:=code D P.code
  legal:=code_legal D P.code P.legal
  coeff:=P.coeff+1
  degree:=P.degree
  stops:=by
    intro x
    change (code D P.code).q≤(iterate (step .search (some (code D P.code)) x)
      (initial .search (some (code D P.code)) (newBudget P x)) (newBudget P x)).state
    have hroom:=room P x
    have ht: firstTime P x≤newBudget P x:=by omega
    have hstop:=(flush_at D P x (newBudget P x) ht).1
    have he:=frozen_iter (code D P.code) x (initial .search (some (code D P.code)) (newBudget P x))
      (firstTime P x+1) (newBudget P x-(firstTime P x+1)) (Nat.le_of_eq hstop.symm)
    rw [show firstTime P x+1+(newBudget P x-(firstTime P x+1))=newBudget P x by omega] at he
    rw [he,hstop]; exact Nat.le_refl _

theorem compiled_first (D : Filter) (P : Routine) (x : Bits) :
    firstTime (compiled D P) x=firstTime P x+1 := by
  have ht:=room P x
  have hp:firstTime P x≤newBudget P x:=by omega
  have hs: (code D P.code).q≤(sourceAt (compiled D P) x (newBudget P x) (firstTime P x+1)).state :=
    Nat.le_of_eq (flush_at D P x (newBudget P x) hp).1.symm
  have hl : ∀ j<firstTime P x+1,
      (sourceAt (compiled D P) x (newBudget P x) j).state<(compiled D P).code.q := by
    intro j hj
    change (iterate (step .search (some (code D P.code)) x)
      (initial .search (some (code D P.code)) (newBudget P x)) j).state<(code D P.code).q
    rw [run_prefix D P x (newBudget P x) j hp (by omega)]
    exact st_bound D P.code _ _ (scan_bound D _)
  have he: firstTerminal (step .search (some (compiled D P).code) x) (compiled D P).code.q
      (initial .search (some (compiled D P).code) (budget (compiled D P) x))
      (budget (compiled D P) x)=some (firstTime P x+1):=
    (firstTerminal_exact _ _ _ _ _).mpr ⟨ht,hs,hl⟩
  unfold firstTime
  rw [he]
  rfl

theorem compiled_value (D : Filter) (P : Routine) (x : Bits) :
    value (compiled D P) x=finish D (value P x) := by
  unfold value
  rw [compiled_first]
  exact (flush_at D P x (newBudget P x) (by have:=room P x;omega)).2

#print axioms nonempty
#print axioms origin
#print axioms run_prefix
#print axioms flush_at
#print axioms frozen_iter
#print axioms room
#print axioms compiled_first
#print axioms compiled_value
end ATG.PaperII.SourceOutputRoutine
