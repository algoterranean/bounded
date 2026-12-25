import PaperIVCoordinateOracle1087
namespace ATG.PaperIVCRTWidths1088
open ATG.PaperIVPrimeSupply1079 ATG.PaperIVCoordinate1087

theorem listProd_bound (l : List Nat) (B : Nat) (h : ∀ p∈l,p≤B) :
    l.prod≤B^l.length := by
  induction l with
  | nil => simp
  | cons p l ih =>
    have hp := h p (by simp)
    have hl := ih (fun q hq => h q (by simp [hq]))
    simpa [List.prod_cons,List.length_cons,pow_succ,Nat.mul_comm] using Nat.mul_le_mul hp hl

/-- Conservative, entirely polynomial register width for every subset
of the finite request list. The product itself can be exponential in
the input length but is never represented in unary. -/
theorem CRT_product_bitbound (l : List Nat) (B : Nat)
    (hL : l.length≤B+1) (hB : ∀ p∈l,p≤B) :
    l.prod<2^(B*(B+1)+1) := by
  have hb : B≤2^B := Nat.lt_two_pow_self.le
  calc
    _ ≤ B^l.length := listProd_bound l B hB
    _ ≤ (2^B)^l.length := Nat.pow_le_pow_left hb _
    _ = 2^(B*l.length) := by rw [pow_mul]
    _ ≤ 2^(B*(B+1)) := Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul_left _ hL)
    _ < 2^(B*(B+1)+1) := by
      rw [pow_succ]
      have hpos : 0<2^(B*(B+1)) := by positivity
      omega

theorem sublist_intermediates (n : Nat) (l : List Nat) (h : List.Sublist l (oddPrimeList n))
    (r : Nat → Nat) :
    l.prod<2^(primeBound n*(primeBound n+1)+1) ∧
      crtList l r<2^(primeBound n*(primeBound n+1)+1) := by
  have hlen : l.length≤primeBound n+1 := by
    have hs := h.length_le
    have hh := List.length_filter_le (fun p : Nat => decide (p.Prime∧p≠2)) (List.range (primeBound n+1))
    rw [List.length_range] at hh
    exact hs.trans hh
  have hbound : ∀ p∈l, p≤primeBound n := by
    intro p hp
    have hm := h.subset hp
    simp [oddPrimeList] at hm
    omega
  have hprime : ∀ p∈l,p.Prime := by
    intro p hp
    have hm := h.subset hp
    simp [oddPrimeList] at hm
    exact hm.2.1
  have hnodup : l.Nodup := (oddPrimeList_nodup n).sublist h
  have hb := CRT_product_bitbound l (primeBound n) hlen hbound
  exact ⟨hb,(crtList_spec l r hnodup hprime).1.trans hb⟩

/-- Width in terms of the full binary source input. All intermediate
CRT tail products and canonical residues fit in this polynomial width,
independent of the (unknown) satisfying count. -/
theorem source_CRT_width (xs : List Bool) (n m : Nat) (F : ATG.PaperIVCoordinate1077.CNF3 n m)
    (hs : sourceDecode xs=some ⟨n,m,F⟩) (l : List Nat) (hl : List.Sublist l (oddPrimeList n))
    (r : Nat → Nat) :
    l.prod<2^(primeBound xs.length*(primeBound xs.length+1)+1) ∧
      crtList l r<2^(primeBound xs.length*(primeBound xs.length+1)+1) := by
  have hns := sourceDecode_size _ _ _ _ hs
  have hpow := Nat.pow_le_pow_left (show n+2≤xs.length+2 by omega) 2
  have hp : primeBound n≤primeBound xs.length := by unfold primeBound; omega
  have hmul := Nat.mul_le_mul hp (Nat.succ_le_succ hp)
  have hex := Nat.pow_le_pow_right (by decide : 0<2) (Nat.succ_le_succ hmul)
  exact ⟨(sublist_intermediates n l hl r).1.trans_le hex,(sublist_intermediates n l hl r).2.trans_le hex⟩

#print axioms listProd_bound
#print axioms CRT_product_bitbound
#print axioms sublist_intermediates
#print axioms source_CRT_width
end ATG.PaperIVCRTWidths1088
