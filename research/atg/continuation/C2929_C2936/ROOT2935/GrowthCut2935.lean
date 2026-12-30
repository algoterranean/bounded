import Std

namespace ROOT2935

/-- Pure finite recurrence kernel underlying the external full length cut. -/
def orbit (H : Nat → Nat) (b : Nat) : Nat → Nat
  | 0 => b
  | r+1 => H (orbit H b r)

def InCut (H : Nat → Nat) (b n : Nat) : Prop :=
  ∃ r, n ≤ orbit H b r

theorem cut_initial {H : Nat → Nat} {b x y : Nat}
    (h : InCut H b y) (hle : x ≤ y) : InCut H b x := by
  obtain ⟨r,hr⟩ := h
  exact ⟨r,Nat.le_trans hle hr⟩

theorem cut_closed {H : Nat → Nat} {b n : Nat}
    (mono : ∀ x y, x ≤ y → H x ≤ H y)
    (hn : InCut H b n) : InCut H b (H n) := by
  obtain ⟨r,hr⟩ := hn
  exact ⟨r+1,mono n _ hr⟩

theorem cut_add {H : Nat → Nat} {b x y : Nat}
    (large : ∀ n, n+n ≤ H n)
    (hx : InCut H b x) (hy : InCut H b y) :
    InCut H b (x+y) := by
  have step : ∀ r, orbit H b r ≤ orbit H b (r+1) := by
    intro r
    exact Nat.le_trans (by omega : orbit H b r ≤ orbit H b r + orbit H b r)
      (large _)
  have lev : ∀ r s, r ≤ s → orbit H b r ≤ orbit H b s := by
    intro r s h
    induction h with
    | refl => exact Nat.le_refl _
    | @step k hk ih => exact Nat.le_trans ih (step k)
  obtain ⟨r,hr⟩ := hx
  obtain ⟨s,hs⟩ := hy
  have hx' := Nat.le_trans hr (lev r (max r s) (Nat.le_max_left _ _))
  have hy' := Nat.le_trans hs (lev s (max r s) (Nat.le_max_right _ _))
  exact ⟨max r s+1, Nat.le_trans (Nat.add_le_add hx' hy') (large _)⟩

/-- Window bound checks every represented index, not merely the end of an
iterate or a selected finite list of old queries. -/
theorem get_clock {T H : Nat → Nat} {d n : Nat}
    (hwin : ∀ r m, m ≤ orbit H (d+2) r → T m ≤ (m+2)^d)
    (hn : InCut H (d+2) n) : T n ≤ (n+2)^d := by
  obtain ⟨r,hr⟩ := hn
  exact hwin r n hr

/-- If a code's full maximum is represented and H is closed, its finite
iterates remain represented. Used for necessity with the same standard e. -/
theorem orbit_closed {H : Nat → Nat} {J : Nat → Prop} {b : Nat}
    (hb : J b) (closure : ∀ n, J n → J (H n)) :
    ∀ r, J (orbit H b r) := by
  intro r
  induction r with
  | zero => exact hb
  | succ r ih => exact closure _ ih

/-- Zero-error bank filter: even a bad random bank cannot produce a false
YES once an actual NP query has checked its empirical advice soundness. -/
theorem bank_no_false_yes {I F W C Y : Type}
    (Val : F → W → Prop) (accept : I → F → C → Prop)
    (query : Y → F)
    (h : ∃ i, (¬ ∃ f w c, Val f w ∧ accept i f c) ∧
      ∃ y c, accept i (query y) c) :
    ∃ y, ¬ ∃ w, Val (query y) w := by
  obtain ⟨i,hs,y,c,ha⟩ := h
  refine ⟨y,?_⟩
  rintro ⟨w,hw⟩
  exact hs ⟨query y,w,c,hw,ha⟩

#print axioms cut_initial
#print axioms cut_closed
#print axioms cut_add
#print axioms get_clock
#print axioms orbit_closed
#print axioms bank_no_false_yes
end ROOT2935
