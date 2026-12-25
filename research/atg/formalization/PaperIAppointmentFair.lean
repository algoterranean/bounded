import PaperIAppointmentSeed

/-! Explicit fair noncircular scheduling of all countably many candidate
terms. Support i is one plus the largest advice index occurring in term i
(or zero). Dummy stages are permitted. No dependence on the verdicts. -/
namespace PaperI.AppointmentFair
open PaperI.Native PaperI.AppointmentSeed PaperI.TerminalAmbient
open ATG.NonstandardArithmetic Filter
noncomputable section

def slot (support : Nat→Nat) : Nat→Nat
  | 0=>support 0
  | n+1=>max (slot support n+1) (support (n+1))

theorem slot_support (support : Nat→Nat) (j : Nat) : support j≤slot support j := by
  cases j <;> simp [slot]

theorem slot_step (support : Nat→Nat) (j : Nat) : slot support j<slot support (j+1) := by
  simp only [slot]
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

theorem slot_injective (support : Nat→Nat) : Function.Injective (slot support) :=
  (strictMono_nat_of_lt_succ (slot_step support)).injective

def scheduledIndex (support : Nat→Nat) (j : Nat) : Option Nat := by
  classical
  exact if h : ∃ i,slot support i=j then some (Classical.choose h) else none

theorem scheduled_at (support : Nat→Nat) (j : Nat) :
    scheduledIndex support (slot support j)=some j := by
  unfold scheduledIndex
  let h : ∃ i, slot support i=slot support j := ⟨j,rfl⟩
  simp only [dif_pos h,Option.some.injEq]
  exact slot_injective support (Classical.choose_spec h)

theorem scheduled_support {support : Nat→Nat} {j i : Nat}
    (h : scheduledIndex support j=some i) : support i≤j := by
  unfold scheduledIndex at h
  split at h
  next hs =>
    have he := Option.some.inj h
    subst i
    exact (slot_support support _).trans (Classical.choose_spec hs).le
  next => contradiction

/-- Evaluation only receives the finite number prefix declared by the
term. The scheduler cannot supply its own appointed constant. -/
def scheduledCode {X : Type} (support : Nat→Nat) (eval : Nat→X→List Nat→Bits)
    (dummy : Bits) (j : Nat) (x : X) (ts : List Nat) : Bits :=
  match scheduledIndex support j with
  | none=>dummy
  | some i=>eval i x (ts.take (support i))

theorem scheduled_candidate {X : Type} (support : Nat→Nat) (eval : Nat→X→List Nat→Bits)
    (dummy : Bits) (j : Nat) (x : X) (ts : List Nat) :
    scheduledCode support eval dummy (slot support j) x (ts.take (slot support j)) =
      eval j x (ts.take (support j)) := by
  simp [scheduledCode,scheduled_at,List.take_take,Nat.min_eq_left (slot_support support j)]

/-- Actual simultaneous seed: every separately enumerated candidate
eventually receives its own appointment and depends only on its earlier
advice slots. The uniform finite-avoidance premise remains explicit. -/
theorem fair_simultaneous_seed {X : Type} (budget T : X→Nat)
    (support : Nat→Nat) (eval : Nat→X→List Nat→Bits) (dummy : Bits)
    (C : X→Nat→Bits) (Avoid : Nat→X→(Nat→Nat)→Prop)
    (hf : ∀ k,∃ x, k≤budget x ∧ ∀ a : Nat→Nat,(∀ j,a j≤T x)→∀ j<k,Avoid j x a) :
    ∃ x : Nat→X,∃ ts : Nat→List Nat,
      (∀ i, i≤budget (x i)) ∧ (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤T (x i)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),Avoid j (x i) (fun m=>(ts i).getD m 0)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),
        PaperI.TerminalAmbient.Selected PaperI.NativeFormula.listModel
          (fun a=>Yes PaperI.NativeFormula.listModel (eval j (x i) ((ts i).take (support j))) (C (x i) a))
          (T (x i)) ((ts i).getD (slot support j) 0)) := by
  obtain ⟨x,ts,hx,hlen,hb,ha,hs⟩ := simultaneous_seed budget T
    (scheduledCode support eval dummy) C Avoid hf
  refine ⟨x,ts,hx,hlen,hb,ha,?_⟩
  intro j
  exact (hs (slot support j)).mono (by
    intro i hi
    unfold Sched at hi
    rw [scheduled_candidate] at hi
    exact hi)

#print axioms slot_support
#print axioms slot_step
#print axioms slot_injective
#print axioms scheduled_at
#print axioms scheduled_support
#print axioms scheduled_candidate
#print axioms fair_simultaneous_seed
end
end PaperI.AppointmentFair
