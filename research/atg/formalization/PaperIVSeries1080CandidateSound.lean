import PaperIVSeries1080Candidate

namespace ATG.PaperIVSeries1080.Candidate
open ATG.PaperIVSeries1077
open PaperI.NativeFormula ATG.TwoSorted

noncomputable def fieldBit (p : Prop) : F₂ := by classical exact if p then 1 else 0

theorem fieldBit_iff {p q : Prop} (h:p↔q) : fieldBit p=fieldBit q := by
  rw [propext h]

theorem fieldBit_and (p q : Prop) : fieldBit (p∧q)=fieldBit p*fieldBit q := by
  classical
  by_cases hp:p <;> by_cases hq:q <;> simp [fieldBit,hp,hq]

theorem fieldBit_xor (p q : Prop) : fieldBit (Xor p q)=fieldBit p+fieldBit q := by
  classical
  by_cases hp:p <;> by_cases hq:q <;> simp [fieldBit,Xor,hp,hq]
  exact (show (1:F₂)+(1:F₂)=0 by decide).symm

noncomputable def leftMatrix (q : Nat) (E : List Bool) : Matrix (Fin 1) (Fin q) F₂ :=
  Matrix.of fun _ j=>fieldBit (left E j.val)
noncomputable def bulkMatrix (q : Nat) (E : List Bool) : Matrix (Fin q) (Fin q) F₂ :=
  Matrix.of fun i j=>fieldBit (bulk E q i.val j.val)
noncomputable def rightMatrix (q : Nat) (E : List Bool) : Matrix (Fin q) (Fin 1) F₂ :=
  Matrix.of fun i _=>fieldBit (right E q i.val)
noncomputable def stateMatrix (q : Nat) (W : List Bool) (i : Nat) : Matrix (Fin 1) (Fin q) F₂ :=
  Matrix.of fun _ j=>fieldBit (state W q i j.val)

theorem parity_sum (P : Nat→Prop) (A B : Nat→Prop) (q : Nat) (h0 : ¬P 0)
    (h : ∀ k<q,P (k+1)↔Xor (P k) (A k∧B k)) :
    ∀ k≤q,fieldBit (P k)=∑ j∈Finset.range k,fieldBit (A j)*fieldBit (B j) := by
  intro k hk
  induction k with
  | zero => simp [fieldBit,h0]
  | succ k ih =>
    rw [fieldBit_iff (h k (by omega)),fieldBit_xor,fieldBit_and,ih (by omega),Finset.sum_range_succ]

/-- Every supplied actual unary stationary chronology accepted by the
literal bounded local checks gives the ordinary matrix product value.
No assumption of existence of histories is used in soundness. -/
theorem candidate_sound (q n b : Nat) (E W : List Bool)
    (h : CLocal q n b E W) :
    stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) n = (b:F₂) := by
  obtain ⟨hv,hlen,hmark,hb,hinit,hstep,h0,hfin,hbfin⟩ := h
  have hstate : ∀ i≤n,stateMatrix q W i = leftMatrix q E * (bulkMatrix q E)^i := by
    intro i hi
    induction i with
    | zero =>
      rw [pow_zero,Matrix.mul_one]
      ext r j; exact fieldBit_iff (hinit j.val j.isLt)
    | succ i ih =>
      rw [pow_succ,← Matrix.mul_assoc,← ih (by omega)]
      ext r j
      have hh := hstep i (by omega) j.val j.isLt
      have hpar := parity_sum (par W q n i j.val) (state W q i) (fun k=>bulk E q k j.val)
        q hh.1 hh.2.1 q (le_refl q)
      change fieldBit (state W q (i+1) j.val) = _
      rw [fieldBit_iff hh.2.2,hpar,Matrix.mul_apply]
      change _ = ∑ k : Fin q, fieldBit (state W q i k.val)*fieldBit (bulk E q k.val j.val)
      exact (Fin.sum_univ_eq_sum_range (fun k : Nat => fieldBit (state W q i k)*fieldBit (bulk E q k j.val)) q).symm
  have hpar := parity_sum (dotted W q n) (state W q n) (right E q) q h0 hfin q (le_refl q)
  unfold stationary
  rw [← hstate n (le_refl n),Matrix.mul_apply]
  change (∑ j : Fin q,fieldBit (state W q n j.val)*fieldBit (right E q j.val)) = (b:F₂)
  rw [Fin.sum_univ_eq_sum_range (fun j : Nat => fieldBit (state W q n j)*fieldBit (right E q j)) q]
  rw [← hpar,fieldBit_iff hbfin]
  have hb' : b=0∨b=1 := by omega
  rcases hb' with rfl|rfl <;> simp [fieldBit]

theorem literal_candidate_sound (q n b : Nat) (E W : List Bool)
    (h : Eval listModel (numEnv q n b) (strEnv E W) traceF) :
    stationary (leftMatrix q E) (bulkMatrix q E) (rightMatrix q E) n = (b:F₂) :=
  candidate_sound q n b E W ((trace_exact _ _ _ _ _).mp h)

end ATG.PaperIVSeries1080.Candidate
