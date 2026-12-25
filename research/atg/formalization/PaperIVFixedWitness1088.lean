import PaperIVCoordinateResources1087
namespace ATG.PaperIVFixedWitness1088
open ATG.PaperIVCoordinate1077 ATG.PaperIVCoordinate1087

/-- A fixed length witness has exactly one padding for each legal short mask.
The count is taken over all words of the raw input length, not over a
data-dependent nondeterministic branching degree. -/
def pad (N : Nat) (mask : List Bool) : List Bool :=
  mask ++ List.replicate (N-mask.length) false

def fixedVerify (d : Nat) (input w : List Bool) : Bool :=
  match decode input with
  | none => false
  | some q => decide (w.length = input.length ∧
      w = pad input.length (w.take q.weights.length)) &&
      verify d input (w.take q.weights.length)

def fixedCount (d : Nat) (input : List Bool) : Nat :=
  ((masks input.length).filter (fixedVerify d input)).length

theorem pad_length (N : Nat) (mask : List Bool) (h : mask.length ≤ N) :
    (pad N mask).length=N := by simp [pad]; omega

theorem take_pad (N : Nat) (mask : List Bool) :
    (pad N mask).take mask.length = mask := by simp [pad]

theorem fixedVerify_decode (d : Nat) (input w : List Bool) (q : Query)
    (h : decode input=some q) :
    fixedVerify d input w=true ↔ w.length=input.length ∧
      w=pad input.length (w.take q.weights.length) ∧
      verify d input (w.take q.weights.length)=true := by
  simp [fixedVerify,h,and_assoc]

def Accepted (d : Nat) (input : List Bool) (k : Nat) :=
  { w : List Bool // w.length=k ∧ verify d input w=true }

def Fixed (d : Nat) (input : List Bool) :=
  { w : List Bool // w.length=input.length ∧ fixedVerify d input w=true }

def padEquiv (d : Nat) (input : List Bool) (q : Query)
    (h : decode input=some q) : Accepted d input q.weights.length ≃ Fixed d input where
  toFun x := by
    have hb := (accepted_witness_size input x.val d x.property.2)
    have ht : (pad input.length x.val).take q.weights.length=x.val := by
      exact (congrArg (fun j => (pad input.length x.val).take j) x.property.1.symm).trans (take_pad _ _)
    refine ⟨pad input.length x.val, pad_length _ _ hb, ?_⟩
    exact (fixedVerify_decode d input _ q h).2
      ⟨pad_length _ _ hb, by rw [ht], by rw [ht]; exact x.property.2⟩
  invFun y := by
    have hh := (fixedVerify_decode d input y.val q h).1 y.property.2
    refine ⟨y.val.take q.weights.length, ?_, hh.2.2⟩
    have hb := (decode_polynomial_bounds input q h).2.1
    simp [List.length_take,y.property.1,Nat.min_eq_left hb]
  left_inv x := by
    apply Subtype.ext
    change (pad input.length x.val).take q.weights.length=x.val
    exact (congrArg (fun j => (pad input.length x.val).take j) x.property.1.symm).trans (take_pad _ _)
  right_inv y := by
    apply Subtype.ext
    exact ((fixedVerify_decode d input y.val q h).1 y.property.2).2.1.symm

theorem count_card (k : Nat) (v : List Bool → Bool) :
    ((masks k).filter v).length =
    Nat.card { w : List Bool // w.length=k ∧ v w=true } := by
  classical
  let l := (masks k).filter v
  let S := l.toFinset
  have hS : S.card=l.length := List.toFinset_card_of_nodup ((masks_nodup _).filter _)
  let e : (↥S) ≃ { w : List Bool // w.length=k ∧ v w=true } :=
    { toFun := fun x => ⟨x.val, by simpa [S,l,List.mem_filter,mem_masks_iff] using x.property⟩
      invFun := fun x => ⟨x.val, by simpa [S,l,List.mem_filter,mem_masks_iff] using x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  change l.length=_
  rw [← hS,← Fintype.card_coe S,← Nat.card_eq_fintype_card]
  exact Nat.card_congr e

theorem fixedCount_exact (d : Nat) (input : List Bool) :
    fixedCount d input=acceptedCount d input := by
  cases h : decode input with
  | none => simp [fixedCount,fixedVerify,acceptedCount,h]
  | some q =>
    rw [fixedCount,acceptedCount,h]
    change ((masks input.length).filter (fixedVerify d input)).length = ((masks q.weights.length).filter (verify d input)).length
    rw [count_card,count_card]
    exact Nat.card_congr (padEquiv d input q h).symm

theorem fixedCount_mod (p d : Nat) (input : List Bool) :
    fixedCount d input%p≠0 ↔ modAccept p d input=true := by
  simp [fixedCount_exact,modAccept]

#print axioms pad_length
#print axioms take_pad
#print axioms fixedVerify_decode
#print axioms count_card
#print axioms fixedCount_exact
#print axioms fixedCount_mod
end ATG.PaperIVFixedWitness1088
