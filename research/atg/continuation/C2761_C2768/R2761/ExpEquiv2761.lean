import Std
namespace R2761

def bl (x : Nat) : Nat := if x=0 then 0 else x.log2+1

theorem bl_upper (x : Nat) : x < 2 ^ bl x := by
  by_cases hx : x=0
  · simp [hx,bl]
  · simp only [bl,hx,if_false]
    exact (Nat.log2_lt hx).mp (Nat.lt_succ_self _)

theorem bl_double (x : Nat) (hx : x ≠ 0) : 2 ^ bl x ≤ 2*x := by
  have hn : ¬x.log2 < x.log2 := Nat.lt_irrefl _
  have ha : ¬x < 2 ^ x.log2 := fun h => hn ((Nat.log2_lt hx).mpr h)
  have hb := Nat.le_of_not_gt ha
  simp only [bl,hx,if_false,Nat.pow_succ]
  omega

theorem nested_length_pays (u β : Nat) (h : bl u ≤ bl (bl β)) :
    u ≤ 2*bl β := by
  by_cases hβ : bl β = 0
  · rw [hβ] at h
    have h' : bl u = 0 := by simpa [bl] using h
    have hu := bl_upper u
    rw [h'] at hu
    omega
  · have ha := bl_upper u
    have hb := Nat.pow_le_pow_right (show 0<2 by decide) h
    have hc := bl_double (bl β) hβ
    omega

theorem bl_pow2 (k : Nat) : bl (2^k) = k+1 := by
  have hp : (2:Nat)^k ≠ 0 := Nat.ne_of_gt (Nat.pow_pos (by decide))
  simp [bl,hp,Nat.log2_two_pow]

theorem reverse_marker (u : Nat) :
    bl (bl (2^(2^bl u))) ≥ bl u := by
  rw [bl_pow2]
  have h : 2^bl u + 1 ≠ 0 := Nat.succ_ne_zero _
  have hc : bl u ≤ (2^bl u + 1).log2 := by
    apply Nat.le_of_not_gt
    intro hlt
    have he := (Nat.log2_lt h).mp hlt
    omega
  calc
    bl u ≤ (2^bl u+1).log2 := hc
    _ ≤ (2^bl u+1).log2+1 := Nat.le_succ _
    _ = bl (2^bl u+1) := by
      change _ = (if 2^bl u+1=0 then 0 else _)
      rw [if_neg h]

/-- Logical projection of the paid failure sentence: the two exhaustive
    terminal polarities forbid every short paid counterexample. -/
theorem paid_forces_total {U F B T W : Type}
    (ulen : U→Nat) (flen : F→Nat) (pay : B→Nat)
    (Valid : F→Prop) (Good : U→F→T→Prop)
    (out : T→Bool) (Val : F→W→Prop)
    (pad : U→U) (trace : B→F→T) (wit : B→F→W)
    (hgood : ∀ u b f, Valid f → flen f≤pay b → flen f≤ulen u →
       Good (pad u) f (trace b f))
    (hno : ∀ b f, Valid f → flen f≤pay b → out (trace b f)=false →
       ∀ w, ¬Val f w)
    (hyes : ∀ b f, Valid f → flen f≤pay b → out (trace b f)=true →
       Val f (wit b f))
    (paid : ∀ u, ∃ b f, Valid f ∧ flen f≤pay b ∧
       ∀ t, ∃ w, ∀ z, (¬Good u f t) ∨ (out t=false ∧ Val f w)
         ∨ (out t=true ∧ ¬Val f z)) :
    ∀ u, ∃ b, ulen u < pay b := by
  intro u
  obtain ⟨b,f,hV,hP,hFail⟩ := paid (pad u)
  refine ⟨b,?_⟩
  apply Classical.byContradiction
  intro h
  have hf : flen f ≤ ulen u := Nat.le_trans hP (Nat.le_of_not_gt h)
  obtain ⟨w,hw⟩ := hFail (trace b f)
  rcases hw (wit b f) with hn | ⟨ho,hv⟩ | ⟨ho,hn⟩
  · exact hn (hgood u b f hV hP hf)
  · exact hno b f hV hP ho w hv
  · exact hn (hyes b f hV hP ho)

#print axioms bl_upper
#print axioms bl_double
#print axioms nested_length_pays
#print axioms bl_pow2
#print axioms reverse_marker
#print axioms paid_forces_total
end R2761
