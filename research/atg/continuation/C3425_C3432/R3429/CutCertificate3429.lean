import Std
namespace CutCertificate3429

def IO (P : Nat → Prop) : Prop := ∀ N, ∃ n, N ≤ n ∧ P n

/-- Select a maximal unbounded depth from a finite monotone prefix family.
The cutoff is an external existence statement, not a proof in PV. -/
theorem maximalDepth (R : Nat → Nat → Prop) (r : Nat)
    (h0 : IO (R 0)) (hr : ¬ IO (R (r+1))) :
    ∃ j, j ≤ r ∧ IO (R j) ∧ ¬ IO (R (j+1)) := by
  induction r with
  | zero => exact ⟨0,Nat.le_refl 0,h0,hr⟩
  | succ r ih =>
    by_cases h : IO (R (r+1))
    · exact ⟨r+1,Nat.le_refl _,h,hr⟩
    · obtain ⟨j,hj,hjio,hnext⟩ := ih h
      exact ⟨j,Nat.le_trans hj (Nat.le_succ r),hjio,hnext⟩

theorem tailNo {P : Nat → Prop} (h : ¬ IO P) :
    ∃ N, ∀ n, N ≤ n → ¬ P n := by
  classical
  unfold IO at h
  apply Classical.byContradiction
  intro hn
  apply h
  intro N
  apply Classical.byContradiction
  intro hn'
  apply hn
  exact ⟨N,fun n hn1 hn2 => hn' ⟨n,hn1,hn2⟩⟩

variable {A F P : Type}
variable (Reach : Nat → A → Prop) (Out : Nat → A → F)
variable (Prf : Nat → P → Prop) (Hard : F → Prop) (Len : F → Nat)

def Certified (f : F) : Prop :=
  ∃ n a p, Reach n a ∧ Out n a = f ∧ Prf n p

/-- Certified no-next-prefix reflection transports to actual current output.
This is the logical interface; the object PV Cook/EF reflection is a
separate standard external argument. -/
theorem certifiedSound
    (hr : ∀ n a p, Reach n a → Prf n p → Hard (Out n a)) :
    ∀ f, Certified Reach Out Prf f → Hard f := by
  intro f h
  obtain ⟨n,a,p,ha,he,hp⟩ := h
  rw [← he]; exact hr n a p ha hp

theorem unboundedCertificates
    (hbound : ∀ n a, Reach n a → n ≤ Len (Out n a))
    (h : IO (fun n => (∃ a, Reach n a) ∧ (∃ p, Prf n p))) :
    ∀ N, ∃ f, N ≤ Len f ∧ Certified Reach Out Prf f := by
  intro N
  obtain ⟨n,hn,⟨a,ha⟩,⟨p,hp⟩⟩ := h N
  exact ⟨Out n a,Nat.le_trans hn (hbound n a ha),n,a,p,ha,rfl,hp⟩

/-- No infinite certifier plus a bona-fide reflection verifier forces
absence of bounded proofs on all sufficiently large reached thresholds. -/
theorem eventualHardCut
    (hbound : ∀ n a, Reach n a → n ≤ Len (Out n a))
    (hr : ∀ n a p, Reach n a → Prf n p → Hard (Out n a))
    (noCert : (∀ f, Certified Reach Out Prf f → Hard f) →
       ¬ (∀ N, ∃ f, N ≤ Len f ∧ Certified Reach Out Prf f)) :
    ∃ N, ∀ n, N ≤ n → (∃ a, Reach n a) → ¬ ∃ p, Prf n p := by
  have h : ¬ IO (fun n => (∃ a, Reach n a) ∧ (∃ p, Prf n p)) := by
    intro hi
    exact noCert (certifiedSound Reach Out Prf Hard hr)
      (unboundedCertificates Reach Out Prf Len hbound hi)
  obtain ⟨N,hN⟩ := tailNo h
  exact ⟨N,fun n hn hreach hp => hN n hn ⟨hreach,hp⟩⟩

#print axioms maximalDepth
#print axioms tailNo
#print axioms certifiedSound
#print axioms unboundedCertificates
#print axioms eventualHardCut
end CutCertificate3429
