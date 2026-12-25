import GuardedGroupShift
import GuardedGroupResidue

/-! Hardwired polynomial-length shift menu produces an exact ordinary
Boolean MOD-zero circuit from dense success of a genuine checked family.
All the reads are actual shifted raw coordinates, and the only added
arbitrary fan-ins are ordinary ORs. -/
namespace ATG.GuardedOrbitCover
open ATG.GuardedGateCompiler ATG.ResidueCharacterApprox BigOperators
noncomputable section

theorem varSlots_encoding {N : Nat} (x : Fin N→Bool) :
    varSlots x = (fun j i=>∃ a, (if j=0 then if h:i<N then some (⟨i,h⟩ : Fin N)
      else none else none)=some a ∧ x a=true) := by
  funext j i
  apply propext
  by_cases hj:j=0
  · subst j
    by_cases hi:i<N
    · simp [varSlots,hi]
      constructor
      · rintro ⟨a,ha,hx⟩
        have he : a=⟨i,hi⟩ := Fin.ext ha
        simpa [he] using hx
      · intro hx
        exact ⟨⟨i,hi⟩,rfl,hx⟩
    · simp [varSlots,hi]
      intro a ha
      exact (hi (ha ▸ a.isLt)).elim
  · simp [varSlots,hj]

theorem boolGroup_sum {q N : Nat} [NeZero q] (x : Fin N→Bool) :
    (∑ i, boolGroup (q:=q) x i)=(weight x : ZMod q) := by
  classical
  unfold weight
  rw [Finset.card_filter,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i _
  cases h:x i <;> simp [boolGroup,h]

theorem corrected_zero {q N : Nat} [NeZero q] (x : Fin N→Bool)
    (g : Fin N→ZMod q) :
    (∑ i,(boolGroup (q:=q) x i+g i))=(∑ i,g i) ↔ weight x%q=0 := by
  -- sum over the pointwise addition
  change (∑ i,(boolGroup x i+g i)) = _ ↔ _
  rw [Finset.sum_add_distrib,boolGroup_sum]
  have he : ((weight x : ZMod q)+(∑ i,g i)=∑ i,g i) ↔ (weight x : ZMod q)=0 := by
    constructor
    · intro h; exact add_right_cancel (show (weight x : ZMod q)+(∑ i,g i)=0+(∑ i,g i) by simpa using h)
    · intro h; rw [h,zero_add]
  rw [he]
  constructor
  · intro h
    have hv:=congrArg ZMod.val h
    simpa [ZMod.val_natCast] using hv
  · intro h
    apply ZMod.val_injective
    simpa [ZMod.val_natCast] using h

/-- Actual shift-menu circuit theorem, with a checked acceptance
predicate. The hypothesis is a correct family on every group input,
not a guess that a given candidate's residue is correct. -/
theorem dense_checked_gate (p q N B D K H : Nat) [NeZero q] (hB : 0<B)
    (side : Bool) (fixed : List Bool)
    (S : Finset (Fin N→ZMod q))
    (T : ZMod q→MG)
    (hd : ∀ a,depthBound D (T a)) (hk : ∀ a,fanBound K (T a))
    (hs : ∀ a,smallBound H (T a))
    (hc : ∀ y : Fin N→ZMod q,∀ a:ZMod q,
      holds p (inputBits (joinedInput fixed (groupBits y) side)) (T a)
        ↔ y∈S ∧ (∑ i,y i)=a)
    (hdensity : Fintype.card (Fin N→ZMod q)≤B*S.card) :
    ∃ G : MG,depthBound (D+2) G ∧ fanBound (max (B*(N*q+1)) (max K 1)) G ∧
      smallBound H G ∧ ∀ x : Fin N→Bool,holds p (varSlots x) G↔weight x%q=0 := by
  classical
  obtain ⟨z,hz,hcover⟩:=qary_shift_cover q N B S hB hdensity
  let G (i : Fin z.length) := z.get i
  have hshift (i : Fin z.length) :
      ∃ U : MG,depthBound (1+D) U ∧ fanBound (max K 1) U ∧ smallBound H U ∧
        ∀ x : Fin N→Bool,holds p (varSlots x) U↔
          (boolGroup x+G i)∈S ∧ (∑ j,(boolGroup (q:=q) x j+G i j))=(∑ j,G i j) := by
    obtain ⟨U,hU₁,hU₂,hU₃,hU₄⟩ := shifted_gate p side fixed (G i) (T (∑ j,G i j)) D K H
      (hd _) (hk _) (hs _)
    exact ⟨U,hU₁,hU₂,hU₃,fun x=>(hU₄ x).trans (hc (boolGroup x+G i) _)⟩
  choose U hU using hshift
  refine ⟨.any z.length U,?_,?_,fun i=>(hU i).2.2.1,?_⟩
  · intro i
    exact depth_le (by omega : 1+D≤D+1) _ (hU i).1
  · refine ⟨by rw [hz]; exact le_max_left ..,fun i=>fan_mono (le_max_right ..) _ (hU i).2.1⟩
  · intro x
    change (∃ i : Fin z.length,holds p (varSlots x) (U i)) ↔ _
    constructor
    · rintro ⟨i,hi⟩
      exact (corrected_zero x (G i)).mp (((hU i).2.2.2 x).mp hi).2
    · intro hx
      obtain ⟨g,hg,hS⟩ := hcover (boolGroup x)
      obtain ⟨i,hi⟩ := List.mem_iff_get.mp hg
      refine ⟨i,((hU i).2.2.2 x).mpr ⟨?_,(corrected_zero x (G i)).mpr hx⟩⟩
      change boolGroup x + z.get i ∈ S
      rw [hi]
      exact hS

#print axioms varSlots_encoding
#print axioms boolGroup_sum
#print axioms corrected_zero
#print axioms dense_checked_gate
end
end ATG.GuardedOrbitCover
