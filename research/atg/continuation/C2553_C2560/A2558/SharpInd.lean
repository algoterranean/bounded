import Lean
namespace ATG.SharpInd2558

/-- Universal correctness clauses for the short existential witness
give the exact bounded quantifier equivalence. -/
theorem exists_elim (B : Nat) (P : Nat → Prop) (e : Prop) (w : Nat)
    (hit : e → w≤B ∧ P w)
    (complete : ∀ i≤B, P i → e) :
    e ↔ ∃ i≤B,P i := by
  constructor
  · intro he
    exact ⟨w,(hit he).1,(hit he).2⟩
  · rintro ⟨i,hi,hp⟩
    exact complete i hi hp

theorem forall_elim (B : Nat) (P : Nat → Prop) (e : Prop) (w : Nat)
    (bad : e → w≤B ∧ ¬ P w)
    (complete : ∀ i≤B, ¬ P i → e) :
    ¬ e ↔ ∀ i≤B,P i := by
  classical
  constructor
  · intro ne i hi
    by_cases hp : P i
    · exact hp
    · exact False.elim (ne (complete i hi hp))
  · intro h he
    exact (bad he).2 (h w (bad he).1)

def firstFalse (p : Nat → Bool) : Nat → Option Nat
  | 0 => if p 0 then none else some 0
  | n+1 =>
      match firstFalse p n with
      | some i => some i
      | none => if p (n+1) then none else some (n+1)

theorem firstFalse_spec (p : Nat → Bool) (B : Nat) :
    match firstFalse p B with
    | none => ∀ i≤B,p i=true
    | some m => m≤B ∧ p m=false ∧ ∀ i<m,p i=true := by
  induction B with
  | zero =>
    by_cases h : p 0=true
    · simp [firstFalse,h]
    · have hf : p 0=false := by
        cases hp : p 0 <;> simp [hp] at h ⊢
      simp [firstFalse,hf]
  | succ B ih =>
    cases hs : firstFalse p B with
    | none =>
      have hprev : ∀ i≤B,p i=true := by simpa [hs] using ih
      by_cases h : p (B+1)=true
      · simp only [firstFalse,hs,h,if_true]
        intro i hi
        by_cases he : i=B+1
        · simpa [he] using h
        · exact hprev i (by omega)
      · have hf : p (B+1)=false := by
          cases hp : p (B+1) <;> simp [hp] at h ⊢
        simp only [firstFalse,hs,hf]
        exact ⟨Nat.le_refl _,hf,fun i hi => hprev i (by omega)⟩
    | some m =>
      have hm : m≤B ∧ p m=false ∧ ∀ i<m,p i=true := by simpa [hs] using ih
      simp only [firstFalse,hs]
      exact ⟨by omega,hm.2.1,hm.2.2⟩

/-- No induction hypothesis on P is needed beyond the local step;
the supplied first-failure clauses alone force the bounded instance. -/
theorem bounded_ind_from_least (B : Nat) (P : Nat → Prop) (m : Nat)
    (hit : ∀ j≤B, ¬ P j → m≤j ∧ ¬ P m)
    (before : ∀ i<m,P i)
    (base : P 0) (step : ∀ i<B,P i → P (i+1)) :
    ∀ j≤B,P j := by
  classical
  intro j hj
  by_cases hp : P j
  · exact hp
  · have hm := hit j hj hp
    cases hzero : m with
    | zero => exact False.elim (hm.2 (by simpa [hzero] using base))
    | succ k =>
      have hkm : k<m := by omega
      have hkb : k<B := by omega
      have hsucc := step k hkb (before k hkm)
      exact False.elim (hm.2 (by simpa [hzero] using hsucc))

/-- Prefix-chain PIND: the actual cut map and its half identities
are supplied as universal graph laws. The least failure is an index
bounded by length, not an arbitrary long witness. -/
theorem pind_from_prefix {W : Type} (half : W → W) (zero x : W)
    (L : Nat) (cut : Nat → W) (P : W → Prop) (m : Nat)
    (pzero : cut 0=zero) (plast : cut L=x)
    (pstep : ∀ j<L, half (cut (j+1))=cut j)
    (hit : ∀ j≤L,¬ P (cut j) → m≤j ∧ ¬ P (cut m))
    (before : ∀ j<m,P (cut j))
    (base : P zero) (step : ∀ y,P (half y) → P y) :
    P x := by
  have hbase : P (cut 0) := by rw [pzero]; exact base
  have hstep : ∀ j<L, P (cut j) → P (cut (j+1)) := by
    intro j hj hp
    apply step
    rw [pstep j hj]
    exact hp
  have hlast := bounded_ind_from_least L (fun j=>P (cut j)) m hit before hbase hstep L (Nat.le_refl L)
  simpa [plast] using hlast

#print axioms exists_elim
#print axioms forall_elim
#print axioms firstFalse_spec
#print axioms bounded_ind_from_least
#print axioms pind_from_prefix
end ATG.SharpInd2558
