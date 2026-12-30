import Std
namespace A2390

/-- Abstract local bounded graph interface: no totality of uncapped powers. -/
theorem capped_graph_step (E : Nat → Nat → Prop) (b T i x y : Nat)
    (hb : 1 ≤ b) (hu : ∀ i x y, E i x → E i y → x=y)
    (hf : ∀ i x, E i x → E (i+1) (b*x))
    (hr : ∀ i y, E (i+1) y → ∃ x, E i x ∧ y=b*x)
    (hx : (x<T ∧ E i x) ∨ (x=T ∧ ∀ v<T, ¬E i v))
    (hy : (y<T ∧ E (i+1) y) ∨ (y=T ∧ ∀ v<T, ¬E (i+1) v)) :
    y=min T (b*x) := by
  rcases hx with ⟨hxt,hxe⟩|⟨hxeq,hxn⟩
  · rcases hy with ⟨hyt,hye⟩|⟨hyeq,hyn⟩
    · have e:=hu (i+1) y (b*x) hye (hf i x hxe)
      rw [← e,Nat.min_eq_right (Nat.le_of_lt hyt)]
    · have hle : T≤b*x := by
        by_cases h : T≤b*x
        · exact h
        · exact False.elim (hyn (b*x) (by omega) (hf i x hxe))
      rw [hyeq,Nat.min_eq_left hle]
  · subst x
    have hle : T≤b*T := by
      calc
        T = 1*T := by simp
        _ ≤ b*T := Nat.mul_le_mul_right T hb
    rw [Nat.min_eq_left hle]
    rcases hy with ⟨hyt,hye⟩|⟨rfl,_⟩
    · obtain ⟨x,hxe,he⟩ := hr i y hye
      have hxy : x≤y := by
        rw [he]
        calc
          x=1*x := by simp
          _≤b*x := Nat.mul_le_mul_right x hb
      exact False.elim (hxn x (by omega) hxe)
    · rfl

theorem gain_linear (b n : Nat) (hb : 2≤b) : n+1≤b^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ]
    have hm := Nat.mul_le_mul ih hb
    omega

theorem compare_old (b B k d t : Nat) (hbase : b≤B^k) (v : Nat→Nat)
    (h0 : v 0=1) (ht : v d=t)
    (hs : ∀ i<d, v (i+1)=min t (b*v i)) : t≤B^(k*d) := by
  have h : ∀ i≤d, v i≤B^(k*i) := by
    intro i; induction i with
    | zero => simp [h0]
    | succ i ih =>
      intro hle
      rw [hs i (by omega), Nat.mul_succ, Nat.pow_add]
      exact Nat.le_trans (Nat.min_le_right _ _) (by
        rw [Nat.mul_comm b]
        exact Nat.mul_le_mul (ih (by omega)) hbase)
  rw [← ht]
  exact h d (Nat.le_refl _)

theorem overhead (B k d t M c U : Nat) (hB : 2≤B)
    (ht : t≤B^(k*d)) (hU : U≤(B*t*M)^c) :
    U≤B^(c*(k*d+M+1)) := by
  have hm : M≤B^M := Nat.le_trans (by omega) (gain_linear B M hB)
  have hprod : B*t*M≤B^(k*d+M+1) := by
    rw [Nat.pow_succ,Nat.pow_add]
    calc
      B*t*M = (t*M)*B := by ac_rfl
      _ ≤ (B^(k*d)*B^M)*B := Nat.mul_le_mul_right B (Nat.mul_le_mul ht hm)
  exact Nat.le_trans hU (by
    rw [Nat.mul_comm c, Nat.pow_mul]
    exact Nat.pow_le_pow_left hprod c)

theorem degree_before_inputs {Input Code : Type}
    (transform : Code → Nat → Code) (degree : Code → Nat → Nat)
    (A B : Code → Nat → Input → Prop)
    (h : ∀ e d x, A e d x → B (transform e d) (degree e d) x)
    (ha : ∃ e d, ∀ x, A e d x) : ∃ e d, ∀ x, B e d x := by
  obtain ⟨e,d,he⟩ := ha
  exact ⟨transform e d,degree e d,fun x => h e d x (he x)⟩

#print axioms capped_graph_step
#print axioms gain_linear
#print axioms compare_old
#print axioms overhead
#print axioms degree_before_inputs
end A2390
