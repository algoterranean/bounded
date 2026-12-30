import Std
namespace R2393
-- Sorted distinct-group witness avoids unsorted PHP/counting.
theorem monotone_gap (g : Nat → Nat) (k : Nat)
    (hstep : ∀ i, i+1<k → g i<g (i+1))
    (i j : Nat) (hj : i+j<k) : g i+j ≤ g (i+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hprev : i+j<k := by omega
    have hh : g i+j ≤ g (i+j) := ih hprev
    have hs := hstep (i+j) (by omega)
    have he : i+(j+1)=i+j+1 := by omega
    rw [he]
    omega

theorem sorted_all_groups (g : Nat → Nat) (k : Nat)
    (hbound : ∀ i, i<k → g i<k)
    (hstep : ∀ i, i+1<k → g i<g (i+1))
    (i : Nat) (hi : i<k) : g i=i := by
  have hlow := monotone_gap g k hstep 0 i (by omega)
  have hlow' : i ≤ g i := by simp at hlow; omega
  have hlast := hbound (k-1) (by omega)
  have hgap := monotone_gap g k hstep i (k-1-i) (by omega)
  have he : i+(k-1-i)=k-1 := by omega
  rw [he] at hgap
  omega

theorem group_strict (K v w r s c d : Nat)
    (hc : c<K) (hd : d<K)
    (hv : v=r*K+c) (hw : w=s*K+d)
    (hvw : v<w) (hne : r≠s) : r<s := by
  by_cases h : r<s
  · exact h
  · have hsr : s+1≤r := by omega
    have hmul := Nat.mul_le_mul_right K hsr
    rw [Nat.add_mul] at hmul
    simp at hmul
    omega

theorem conflict_free_extract {I : Type} (pol : I → Bool) (var : I → Nat)
    (sel : I → Prop)
    (hc : ∀ x y, sel x → sel y → var x=var y → pol x=pol y)
    (a : Nat → Bool) (ha : ∀ v, a v=true ↔ ∃ x,sel x ∧ var x=v ∧ pol x=true)
    (i : I) (hi : sel i) : a (var i)=pol i := by
  cases hp : pol i with
  | true => exact (ha _).mpr ⟨i,hi,rfl,hp⟩
  | false =>
    cases hv : a (var i) with
    | false => rfl
    | true =>
      obtain ⟨j,hj,hv',hp'⟩ := (ha _).mp hv
      have he := hc j i hj hi hv'
      simp_all

theorem or_gate (a b z : Bool) :
    ((!a || z) && (!b || z) && (a || b || !z)) = true ↔ z = (a || b) := by decide +revert

theorem prefix_or (p v : Nat → Bool) (h0 : p 0=false)
    (hs : ∀ i, p (i+1) = (p i || v i)) (k : Nat) :
    p k=true ↔ ∃ j, j<k ∧ v j=true := by
  induction k with
  | zero => simp [h0]
  | succ k ih =>
    rw [hs,Bool.or_eq_true,ih]
    constructor
    · rintro (⟨j,hj,hv⟩ | hv)
      · exact ⟨j,by omega,hv⟩
      · exact ⟨k,by omega,hv⟩
    · rintro ⟨j,hj,hv⟩
      by_cases he : j=k
      · exact Or.inr (he ▸ hv)
      · exact Or.inl ⟨j,by omega,hv⟩

theorem pad_arithmetic (r : Nat) (hr : 77≤r) :
  ∃ a b : Nat, b<8 ∧ r=8*a+11*b := by
  let b := (3*r)%8
  have hb : b<8 := Nat.mod_lt _ (by decide)
  have hm : r%8=(11*b)%8 := by dsimp [b];omega
  refine ⟨(r-11*b)/8,b,hb,?_⟩
  omega

theorem conditional_case_neutral (B Eq positiveNonproof negativeNonproof : Prop)
    (hp : positiveNonproof)
    (he : Eq → negativeNonproof)
    (hn : B → ¬Eq → negativeNonproof)
    (hb : B) : positiveNonproof ∧ negativeNonproof := by
  classical
  by_cases e : Eq
  · exact ⟨hp,he e⟩
  · exact ⟨hp,hn hb e⟩

#print axioms monotone_gap
#print axioms sorted_all_groups
#print axioms group_strict
#print axioms conflict_free_extract
#print axioms or_gate
#print axioms prefix_or
#print axioms pad_arithmetic
#print axioms conditional_case_neutral
end R2393
