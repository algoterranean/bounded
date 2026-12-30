import Collection
namespace D2554
open G2420 G2420.Hull

/-- Exact earlier radix prefix, not just one isolated witness digit. -/
def prior (B p i : Nat) : Nat := p % B^i

theorem append_prior (B p i k w : Nat) (hi : i≤k) :
    prior B (G2420.append B p k w) i = prior B p i := by
  have hk : B^k = B^i * B^(k-i) := by
    rw [←Nat.pow_add,show i+(k-i)=k by omega]
  unfold prior G2420.append
  rw [hk]
  have he:w*(B^i*B^(k-i))=B^i*(w*B^(k-i)) := by ac_rfl
  rw [he,Nat.add_mul_mod_self_left]

/-- Actual bounded test for a dependent table/proof stream: each row
    is checked against the exact preceding packed stream. -/
def ChainCheck (B k p : Nat) (R : Nat→Nat→Nat→Prop) : Prop :=
  p<B^k ∧ ∀ i,i<k→R i (prior B p i) (digit B p i)

theorem chain_extend (B k p w : Nat) (R : Nat→Nat→Nat→Prop)
    (hB:0<B) (hw:w<B) (old:ChainCheck B k p R) (good:R k p w) :
    ChainCheck B (k+1) (G2420.append B p k w) R := by
  refine ⟨append_bound _ _ _ _ old.1 hw,?_⟩
  intro i hi
  by_cases h:i<k
  · rw [append_prior _ _ _ _ _ (Nat.le_of_lt h),
      append_digit_old _ _ _ _ _ hB h]
    exact old.2 i h
  · have e:i=k := by omega
    subst i
    rw [append_prior _ _ _ _ _ (by omega),
      append_digit_last _ _ _ _ hB old.1 hw]
    unfold prior
    rw [Nat.mod_eq_of_lt old.1]
    exact good

theorem chain_prefix (B k p j : Nat) (R:Nat→Nat→Nat→Prop)
    (hB:0<B) (hj:j≤k) (h:ChainCheck B k p R) :
    ChainCheck B j (prior B p j) R := by
  refine ⟨Nat.mod_lt _ (Nat.pow_pos hB),?_⟩
  intro i hi
  have hd : B^(i+1) ∣ B^j := by
    refine ⟨B^(j-(i+1)),?_⟩
    rw [←Nat.pow_add,show i+1+(j-(i+1))=j by omega]
  have hei : B^i ∣ B^j := by
    refine ⟨B^(j-i),?_⟩
    rw [←Nat.pow_add,show i+(j-i)=j by omega]
  have hpr : prior B (prior B p j) i=prior B p i := by
    unfold prior
    exact Nat.mod_mod_of_dvd _ hei
  have hdi : digit B (prior B p j) i=digit B p i := by
    unfold digit prior
    have hh:B^(i+1)=B^i*B := by rw [Nat.pow_succ]
    calc
      p % B^j / B^i % B = (p % B^j % (B^i*B))/B^i :=
        (Nat.mod_mul_right_div_self _ _ _).symm
      _ = p % (B^i*B)/B^i := by
        rw [←hh,Nat.mod_mod_of_dvd p hd]
      _ = p/B^i%B := Nat.mod_mul_right_div_self _ _ _
  rw [hpr,hdi]
  exact h.2 i (Nat.lt_of_lt_of_le hi hj)

/-- The dependent analogue of G2420 sharply_bounded_collection.
    The next row depends on the actual previously represented pack,
    not on an independently chosen family of row witnesses. This is
    the needed model induction shape for topological signed tables. -/
theorem sharply_bounded_chain {H : Hull} {D : Solver H}
    (ops : PackOps H) (t B : H.Value)
    (hB : H.U.mem (fun m => 0 < B.val m)) (R : Nat → Nat → Nat → Nat → Prop)
    (row : ∀ i p : H.Value, H.U.mem (fun m => i.val m < bits (t.val m)) →
      H.U.mem (fun m => ChainCheck (B.val m) (i.val m) (p.val m) (R m)) →
      ∃ w : H.Value, H.U.mem (fun m => w.val m < B.val m ∧ R m (i.val m) (p.val m) (w.val m)))
    (C : Strict H D)
    (Ctest : ∀ m x p, C.test m x p ↔
      ChainCheck (B.val m) (min (bits x) (bits (t.val m))) p (R m)) :
    ∃ p : H.Value, H.U.mem (fun m => ChainCheck (B.val m) (bits (t.val m)) (p.val m) (R m)) := by
  classical
  have base : C.holds H.zero := by
    refine ⟨H.zero,H.U.mono (fun m _ => ?_) H.U.whole⟩
    apply (Ctest _ _ _).mpr
    simp only [zero,bits_zero,Nat.zero_min,ChainCheck,Nat.pow_zero]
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
      have ho : ChainCheck (B.val m) (k m) (p.val m) (R m) := h.1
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
      obtain ⟨w,hw⟩ := row K p (H.U.mono (fun _ h => h.1) hg) hp
      let p' : H.Value := ⟨fun m => append (B.val m) (p.val m) (k m) (w.val m),
        ops.appendRep B.property p.property hkrep w.property t.property hkle⟩
      refine ⟨p', H.U.mono (fun m h => (Ctest m _ _).mpr ?_) (H.U.inter (H.U.inter hp hw) (H.U.inter hB hg))⟩
      have new : ChainCheck (B.val m) (k m + 1) (p'.val m) (R m) :=
        chain_extend _ _ _ _ _ h.2.1 h.1.2.1 h.1.1 h.1.2.2
      rw [←h.2.2.2] at new
      exact new
  obtain ⟨p,hp⟩ := strict_PIND C base step t
  exact ⟨p,H.U.mono (fun m h => by simpa only [Nat.min_self] using (Ctest m _ _).mp h) hp⟩


#print axioms append_prior
#print axioms chain_extend
#print axioms chain_prefix
#print axioms sharply_bounded_chain
end D2554
