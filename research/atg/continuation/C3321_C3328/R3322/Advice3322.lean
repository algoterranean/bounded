import Std
namespace R3322

/-- Enumerating candidate advice needs no soundness of decoder:
    only actual validation of returned witness. -/
theorem validated_menu {A W : Type} (menu : List A) (decode : A → W)
    (valid : W → Prop) (a : A)
    (ha : a ∈ menu) (hw : valid (decode a)) :
    ∃ w ∈ menu.map decode, valid w := by
  exact ⟨decode a,List.mem_map.mpr ⟨a,ha,rfl⟩,hw⟩

theorem first_valid {W : Type} (valid : W → Bool) (xs : List W)
    (h : ∃ w ∈ xs, valid w=true) :
    ∃ w, xs.find? valid=some w ∧ valid w=true := by
  induction xs with
  | nil => simp at h
  | cons x xs ih =>
    by_cases hx : valid x=true
    · exact ⟨x,by simp [hx],hx⟩
    · obtain ⟨w,hw,hv⟩ := h
      rcases List.mem_cons.mp hw with rfl|hw
      · exact False.elim (hx hv)
      obtain ⟨z,hz,hy⟩ := ih ⟨w,hw,hv⟩
      exact ⟨z,by simpa [hx] using hz,hy⟩

/-- Every advice word present in the menu can be searched for.
    Both menu cardinality and per-run budget must be charged. -/
theorem menu_mul_cap (base b menu per : Nat)
    (hm : menu≤base^b) (hp : per≤base^b) :
    menu*per ≤ base^(b+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul hm hp

theorem stage_absorb (n s q a d elapsed : Nat)
    (hs : s ≤ (n+2)^q) (hq : 1 ≤ q)
    (hdeg : (q+1)*a ≤ d)
    (ht : elapsed ≤ (n+s+2)^a)
    (hfail : (n+2)^d < elapsed) : False := by
  have hn : n+2 ≤ (n+2)^q := by
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right (by omega : 0<n+2) hq
  have hsum : n+s+2 ≤ 2*(n+2)^q := by omega
  have hbase : 2*(n+2)^q ≤ (n+2)^(q+1) := by
    rw [Nat.pow_succ]
    simpa [Nat.mul_comm] using Nat.mul_le_mul_right ((n+2)^q) (by omega : 2≤n+2)
  have ht' : (n+s+2)^a ≤ (n+2)^((q+1)*a) := by
    rw [Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_trans hsum hbase) _
  have hpow := Nat.pow_le_pow_right (by omega : 0<n+2) hdeg
  exact (Nat.not_lt_of_ge (Nat.le_trans ht (Nat.le_trans ht' hpow))) hfail

/-- A correct genuine terminal record with sound YES can fail its old
    challenge iff it is a NO and submitted Val is genuine. -/
theorem false_no {W : Type} (valid : W → Prop) (a cert : W) (yes : Bool)
    (sound : yes=true → valid cert)
    (fails : ¬ (if yes then valid cert else ¬ valid a)) :
    yes=false ∧ valid a := by
  cases yes with
  | false => simp at fails ⊢; exact fails
  | true => simp at fails; exact False.elim (fails (sound rfl))

/-- If a scheduled candidate already gives a timely output, opposite-bit
    diagonalization defeats it. No history included in the projected bit. -/
theorem diag_bit (b : Bool) : (!b) ≠ b := by cases b <;> decide
theorem projected_timeout {E : Type} (schedule : Nat→E)
    (Run : E→Nat→Nat→Option Bool) (f : Nat→Bool)
    (law : ∀ n b, Run (schedule n) n (2^(n*n))=some b → f n=(!b))
    (e : E) (n : Nat) (hs : schedule n=e)
    (correct : ∀ b, Run e n (2^(n*n))=some b → b=f n) :
    Run e n (2^(n*n))=none := by
  cases h : Run e n (2^(n*n)) with
  | none => rfl
  | some b =>
    have hh := law n b (hs.symm ▸ h)
    have hc := correct b h
    exact False.elim (diag_bit b (hh.symm.trans hc.symm))

#print axioms validated_menu
#print axioms first_valid
#print axioms menu_mul_cap
#print axioms stage_absorb
#print axioms false_no
#print axioms diag_bit
#print axioms projected_timeout
end R3322
