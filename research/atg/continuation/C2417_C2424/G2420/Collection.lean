import PIND

namespace G2420
open Hull

/-- Concrete least-significant-first fixed-width radix pack. The radix is
chosen larger than every possible witness; number of digits is sharply
bounded. Pack append and digit extraction only compute paid powers. -/
def digit (B p i : Nat) : Nat := (p / B ^ i) % B

def append (B p k w : Nat) : Nat := p + w * B ^ k

theorem append_bound (B p k w : Nat) (hp : p < B^k) (hw : w < B) :
    append B p k w < B^(k+1) := by
  unfold append
  calc
    p + w * B^k < B^k + w * B^k := Nat.add_lt_add_right hp _
    _ = (w+1) * B^k := by rw [Nat.add_mul]; simp [Nat.add_comm]
    _ ≤ B * B^k := Nat.mul_le_mul_right _ (by omega)
    _ = B^(k+1) := by rw [Nat.pow_succ,Nat.mul_comm]

theorem append_digit_last (B p k w : Nat) (hB : 0 < B)
    (hp : p < B^k) (hw : w < B) : digit B (append B p k w) k = w := by
  unfold digit append
  rw [Nat.add_mul_div_right _ _ (Nat.pow_pos hB),Nat.div_eq_of_lt hp,Nat.zero_add,Nat.mod_eq_of_lt hw]

theorem append_digit_old (B p i k w : Nat) (hB : 0 < B) (hi : i < k) :
    digit B (append B p k w) i = digit B p i := by
  have hk : B^k = B^i * (B^(k-i)) := by
    rw [←Nat.pow_add,show i+(k-i)=k by omega]
  have hki : B^(k-i) = B * B^(k-i-1) := by
    rw [←Nat.pow_succ',show (k-i-1).succ=k-i by omega]
  unfold digit append
  rw [hk,hki]
  have he : w * (B^i * (B * B^(k-i-1))) = B^i * (B * (w * B^(k-i-1))) := by ac_rfl
  rw [he,Nat.add_mul_div_left _ _ (Nat.pow_pos hB),Nat.add_mul_mod_self_left]

/-- The actual standard bounded verifier for a partially filled pack. -/
def PackCheck (B k p : Nat) (R : Nat → Nat → Prop) : Prop :=
  p < B^k ∧ ∀ i, i<k → R i (digit B p i)

theorem pack_extend (B k p w : Nat) (R : Nat → Nat → Prop)
    (hB : 0<B) (hw : w<B) (old : PackCheck B k p R) (good : R k w) :
    PackCheck B (k+1) (append B p k w) R := by
  refine ⟨append_bound _ _ _ _ old.1 hw,?_⟩
  intro i hi
  by_cases h : i<k
  · rw [append_digit_old _ _ _ _ _ hB h]; exact old.2 i h
  · have e : i=k := by omega
    subst i
    rw [append_digit_last _ _ _ _ hB old.1 hw]
    exact good

/-- Restrict append/extraction to an exponent index paid by a represented
explicit word. These are fixed ordinary FP operations in the binary model,
not unbounded exponentiation assumed total. -/
structure PackOps (H : Hull) where
  minRep : ∀ {x y}, H.rep x → H.rep y → H.rep (fun m => min (x m) (y m))
  appendRep : ∀ {b p k w t}, H.rep b → H.rep p → H.rep k → H.rep w → H.rep t →
    H.U.mem (fun m => k m ≤ bits (t m)) →
    H.rep (fun m => append (b m) (p m) (k m) (w m))
  digitRep : ∀ {b p k t}, H.rep b → H.rep p → H.rep k → H.rep t →
    H.U.mem (fun m => k m ≤ bits (t m)) →
    H.rep (fun m => digit (b m) (p m) (k m))

/-- Conditional on the explicit actual Cook witness maps for the strict
formula whose finite standard matrix is PackCheck, strict PIND constructs
the whole pack. It does not assume a preformed list or a selection function
over all indices. -/
theorem sharply_bounded_collection {H : Hull} {D : Solver H}
    (ops : PackOps H) (t B : H.Value)
    (hB : H.U.mem (fun m => 0 < B.val m)) (R : Nat → Nat → Nat → Prop)
    (row : ∀ i : H.Value, H.U.mem (fun m => i.val m < bits (t.val m)) →
      ∃ w : H.Value, H.U.mem (fun m => w.val m < B.val m ∧ R m (i.val m) (w.val m)))
    (C : Strict H D)
    (Ctest : ∀ m x p, C.test m x p ↔
      PackCheck (B.val m) (min (bits x) (bits (t.val m))) p (R m)) :
    ∃ p : H.Value, H.U.mem (fun m => PackCheck (B.val m) (bits (t.val m)) (p.val m) (R m)) := by
  classical
  have base : C.holds H.zero := by
    refine ⟨H.zero,H.U.mono (fun m _ => ?_) H.U.whole⟩
    apply (Ctest _ _ _).mpr
    simp only [zero,bits_zero,Nat.zero_min,PackCheck,Nat.pow_zero]
    exact ⟨by omega,fun i hi => False.elim (Nat.not_lt_zero i hi)⟩
  have step : ∀ x : H.Value, C.holds (H.halfV x) → C.holds x := by
    intro x hx
    obtain ⟨p,hp0⟩ := hx
    have hp := H.U.mono (fun m h => (Ctest m _ _).mp h) hp0
    let k : Seq := fun m => min (bits (x.val m / 2)) (bits (t.val m))
    let k' : Seq := fun m => min (bits (x.val m)) (bits (t.val m))
    have hkrep : H.rep k := ops.minRep (H.length (H.half x.property)) (H.length t.property)
    have hkle : H.U.mem (fun m => k m ≤ bits (t.val m)) :=
      H.U.mono (fun m _ => Nat.min_le_right _ _) H.U.whole
    rcases H.U.split (fun m => k m = k' m) with he | hn
    · refine ⟨p,H.U.mono (fun m h => (Ctest m _ _).mpr ?_) (H.U.inter hp he)⟩
      have ho : PackCheck (B.val m) (k m) (p.val m) (R m) := h.1
      rw [h.2] at ho
      exact ho
    · have hg : H.U.mem (fun m => k m < bits (t.val m) ∧ k' m = k m + 1) := by
        apply H.U.mono _ hn
        intro m h
        have hxpos : 0 < x.val m := by
          by_cases e : x.val m = 0
          · exact False.elim (h (by simp [k,k',e]))
          · omega
        have hb := bits_half (x.val m) hxpos
        change min (bits (x.val m / 2)) (bits (t.val m)) ≠ min (bits (x.val m)) (bits (t.val m)) at h
        dsimp [k,k']
        omega
      let K : H.Value := ⟨k,hkrep⟩
      obtain ⟨w,hw⟩ := row K (H.U.mono (fun _ h => h.1) hg)
      let p' : H.Value := ⟨fun m => append (B.val m) (p.val m) (k m) (w.val m),
        ops.appendRep B.property p.property hkrep w.property t.property hkle⟩
      refine ⟨p', H.U.mono (fun m h => (Ctest m _ _).mpr ?_) (H.U.inter (H.U.inter hp hw) (H.U.inter hB hg))⟩
      have new : PackCheck (B.val m) (k m + 1) (p'.val m) (R m) :=
        pack_extend _ _ _ _ _ h.2.1 h.1.2.1 h.1.1 h.1.2.2
      rw [←h.2.2.2] at new
      exact new
  obtain ⟨p,hp⟩ := strict_PIND C base step t
  exact ⟨p,H.U.mono (fun m h => by simpa only [Nat.min_self] using (Ctest m _ _).mp h) hp⟩

/-- Full small-number closure plus the literal pack checker gives the exact
logical reading: an accepted pack has every represented valid row, and if
the pack fails a local row, a represented first bad index exists. -/
theorem pack_rows_equiv {H : Hull} (t B p : H.Value)
    (R : Nat → Nat → Nat → Prop) :
    H.U.mem (fun m => ∀ i < bits (t.val m), R m i (digit (B.val m) (p.val m) i)) ↔
      ∀ i : H.Value, H.U.mem (fun m => i.val m < bits (t.val m)) →
        H.U.mem (fun m => R m (i.val m) (digit (B.val m) (p.val m) (i.val m))) := by
  constructor
  · intro h i hi
    exact H.U.mono (fun m q => q.1 _ q.2) (H.U.inter h hi)
  · intro hr
    apply Classical.byContradiction
    intro h
    have hbad := H.U.neg_of_not h
    have hx : H.U.mem (fun m => ∃ i, i < bits (t.val m) ∧ ¬R m i (digit (B.val m) (p.val m) i)) := by
      apply H.U.mono _ hbad
      intro m hm
      classical
      exact Classical.byContradiction (fun hn => hm (fun i hi => Classical.byContradiction (fun hbad => hn ⟨i,hi,hbad⟩)))
    obtain ⟨i,hi⟩ := H.U.exists_choice hx
    let I : H.Value := ⟨i,H.small t.property (H.U.mono (fun _ h => Nat.le_of_lt h.1) hi)⟩
    exact H.U.not_both (hr I (H.U.mono (fun _ h => h.1) hi)) (H.U.mono (fun _ h => h.2) hi)

#print axioms append_bound
#print axioms append_digit_old
#print axioms append_digit_last
#print axioms pack_extend
#print axioms sharply_bounded_collection
#print axioms pack_rows_equiv
end G2420
