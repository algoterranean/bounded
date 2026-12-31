import Std
namespace Z3307

/-- A genuine proof-bearing fast branch or exhaustive fallback both preserve validity. -/
theorem safe_choice {F W : Type} (sat : F→Prop) (cert : F→W→Prop)
    (fast : F→W→Bool) (good : ∀ f w, fast f w=true→cert f w)
    (sound : ∀ f w, cert f w→sat f)
    (fallback : F→Bool) (correct : ∀ f, fallback f=true↔sat f)
    (f : F) (w : W) : (if fast f w then true else fallback f)=true ↔ sat f := by
  cases h : fast f w with
  | false => simpa [h] using correct f
  | true =>
    simp [h,sound f w (good f w h)]

theorem bounded_search_includes (N p : Nat)
    (h : p≤N) (run : Nat→Prop) (ok : ∀ i≤N, run i) : run p := ok p h

theorem family_fast_upper (N t C B : Nat) (h : t≤C*(N+2)^B)
    (hC : C≤(N+2)^C) : t≤(N+2)^(B+C) := by
  calc
    t ≤ C*(N+2)^B := h
    _ ≤ (N+2)^C*(N+2)^B := Nat.mul_le_mul_right _ hC
    _ = (N+2)^(C+B) := by rw [Nat.pow_add]
    _ = (N+2)^(B+C) := by rw [Nat.add_comm C B]

/-- The one-code family timeout claim is refuted by a single common cap. -/
theorem no_timeout_family {I : Type} (elapsed size : I→Nat)
    (d : Nat) (cap : ∀ i, elapsed i ≤ (size i+2)^d) :
    ¬ (∀ k, ∃ i, (size i+2)^k < elapsed i) := by
  intro h
  obtain ⟨i,hi⟩ := h d
  exact (Nat.not_lt_of_ge (cap i)) hi

theorem independent_polarity (Prov : Prop→Prop) (C T : Prop)
    (imp : T→C) (mp : ∀ A B, Prov A→(A→B)→Prov B)
    (nonproof : ¬Prov C) : ¬Prov T :=
  fun h => nonproof (mp T C h imp)

#print axioms safe_choice
#print axioms bounded_search_includes
#print axioms family_fast_upper
#print axioms no_timeout_family
#print axioms independent_polarity
end Z3307
