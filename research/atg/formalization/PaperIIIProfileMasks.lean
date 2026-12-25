import PaperIIIProfileFiber

set_option maxHeartbeats 3000000
namespace ATG.PaperIIICatalan
noncomputable section

def MaskHasProfile {n:Nat} (x : Mask n) (i j : Nat) : Prop :=
  i∈pos Prod.snd x.val ∧ j∈pos Prod.fst x.val ∧
    (∀ r∈pos Prod.snd x.val,i≤r) ∧ (∀ l∈pos Prod.fst x.val,l≤j)

abbrev MaskFiber (n i j : Nat) := {x : Mask n // MaskHasProfile x i j}

noncomputable instance (n i j : Nat) : Fintype (MaskFiber n i j) := Fintype.ofFinite _

def maskFiberEquiv (n i j : Nat) : MaskFiber n i j ≃ ProfileFiber n i j where
  toFun x := ⟨⟨toEndpoints n x.val,by
    intro h
    have hh:=x.property.2.1
    change j∈(toEndpoints n x.val).L at hh
    simp [h] at hh⟩,x.property⟩
  invFun x := ⟨fromEndpoints n x.val.val,by
    unfold MaskHasProfile
    change i∈pos Prod.snd (fromEndpointsRaw n x.val.val) ∧ j∈pos Prod.fst (fromEndpointsRaw n x.val.val) ∧
      (∀ r∈pos Prod.snd (fromEndpointsRaw n x.val.val),i≤r) ∧
      (∀ l∈pos Prod.fst (fromEndpointsRaw n x.val.val),l≤j)
    rw [raw_pos_L,raw_pos_R]
    exact x.property⟩
  left_inv x := Subtype.ext ((endpointEquiv n).left_inv x.val)
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact (endpointEquiv n).right_inv x.val.val

def both : Pair := (true,true)

theorem good_cons_both (xs : List Pair) : Good (both::xs) ↔ Good xs := by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · simpa [Good,lc,rc,both] using h.1
    · intro k
      have hk := h.2 (k+1)
      simpa [lc,rc,both] using hk
  · intro h
    refine ⟨by simpa [lc,rc,both] using h.1,?_⟩
    intro k
    cases k with
    | zero => simp [lc,rc]
    | succ k => simpa [lc,rc,both] using h.2 k

theorem good_snoc_both (xs : List Pair) : Good (xs++[both]) ↔ Good xs := by
  constructor
  · intro h
    refine ⟨by simpa [lc,rc,both,List.countP_append] using h.1,?_⟩
    intro k
    by_cases hk:k≤xs.length
    · simpa [List.take_append_of_le_length hk] using h.2 k
    · rw [List.take_of_length_le (by omega)]
      exact le_of_eq (by simpa [lc,rc,both,List.countP_append] using h.1.symm)
  · intro h
    have he : lc (xs++[both])=rc (xs++[both]) := by
      simp [lc,rc,both,List.countP_append]
      exact h.1
    refine ⟨he,?_⟩
    intro k
    by_cases hk:k≤xs.length
    · simpa [List.take_append_of_le_length hk] using h.2 k
    · rw [List.take_of_length_le (by simp;omega)]
      exact he.ge

theorem extreme_first_both {n : Nat} (x : MaskFiber (n+2) 0 (n+1)) :
    x.val.val[0]?=some both := by
  have hR:= (pos_mem Prod.snd x.val.val 0).mp x.property.1
  cases he : x.val.val[0]? with
  | none => simp [he] at hR
  | some p =>
    rcases p with ⟨l,r⟩
    simp [he] at hR
    subst r
    have hh:=x.val.property.2.2 1
    cases hx:x.val.val with
    | nil => simp [hx] at he
    | cons a xs =>
      have ha : a=(l,true) := by simpa [hx] using he
      subst a
      cases l <;> simp [hx,lc,rc,both] at hh ⊢

theorem extreme_last_both {n : Nat} (x : MaskFiber (n+2) 0 (n+1)) :
    x.val.val[n+1]?=some both := by
  have hL:= (pos_mem Prod.fst x.val.val (n+1)).mp x.property.2.1
  cases he : x.val.val[n+1]? with
  | none => simp [he] at hL
  | some p =>
    rcases p with ⟨l,r⟩
    simp [he] at hL
    subst l
    have hl := x.val.property.1
    have hh:=x.val.property.2.2 (n+1)
    have htot:=x.val.property.2.1
    have hq : x.val.val=(x.val.val.take (n+1))++[(true,r)] := by
      have h:=List.take_succ_eq_append_getElem (l:=x.val.val) (i:=n+1) (by omega)
      have h' : x.val.val[n+1]=(true,r) := by
        rw [List.getElem?_eq_getElem (by omega)] at he
        exact Option.some.inj he
      rw [List.take_of_length_le (by omega),h'] at h
      exact h
    rw [hq] at htot
    have hr:r=true := by
      cases r
      · simp [lc,rc,List.countP_append] at htot hh
        omega
      · rfl
    subst r
    rfl

def extremeToMask (n : Nat) (x : MaskFiber (n+2) 0 (n+1)) : Mask n := by
  let y:=x.val.val.tail.dropLast
  have hlen:=x.val.property.1
  have hfirst:=extreme_first_both x
  have hlast:=extreme_last_both x
  have he : x.val.val=both::(y++[both]) := by
    cases hx:x.val.val with
    | nil => simp [hx] at hlen
    | cons a xs =>
      have ha : a=both := by simpa [hx] using hfirst
      subst a
      have hxs : xs.length=n+1 := by simp [hx] at hlen;omega
      have hlast' : xs[n]?=some both := by simpa [hx] using hlast
      have hget : xs[n]=both := by
        rw [List.getElem?_eq_getElem (by omega)] at hlast'
        exact Option.some.inj hlast'
      have htake := List.take_succ_eq_append_getElem (l:=xs) (i:=n) (by omega)
      rw [List.take_of_length_le (by omega),hget] at htake
      have hdrop : xs.dropLast=xs.take n := by
        rw [List.dropLast_eq_take, hxs]; simp
      simp [y,hx,hdrop]
      exact htake
  refine ⟨y,?_,?_⟩
  · simp [y,List.length_dropLast,List.length_tail,hlen]
  · have hg:=x.val.property.2
    rw [he,good_cons_both,good_snoc_both] at hg
    exact hg

def maskToExtreme (n : Nat) (x : Mask n) : MaskFiber (n+2) 0 (n+1) := by
  let y:=both::(x.val++[both])
  have hlen : y.length=n+2 := by simp [y,x.property.1]
  have hg : Good y := (good_cons_both _).mpr ((good_snoc_both _).mpr x.property.2)
  refine ⟨⟨y,hlen,hg⟩,?_,?_,?_,?_⟩
  · simp [pos_mem,y,both]
  · apply (pos_mem Prod.fst y (n+1)).mpr
    have he : y[n+1]?=some both := by simp [y,x.property.1]
    simp [he,both]
  · intro r hr; omega
  · intro l hl
    have hh:=pos_bound Prod.fst y hl
    omega

def extremeMaskEquiv (n : Nat) : MaskFiber (n+2) 0 (n+1) ≃ Mask n where
  toFun := extremeToMask n
  invFun := maskToExtreme n
  left_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    change both::(x.val.val.tail.dropLast++[both])=x.val.val
    have hfirst:=extreme_first_both x
    have hlast:=extreme_last_both x
    cases hx:x.val.val with
    | nil => simp [hx] at hfirst
    | cons a xs =>
      have ha : a=both := by simpa [hx] using hfirst
      subst a
      have hxlen : xs.length=n+1 := by have hh:=x.val.property.1;simp [hx] at hh;omega
      have he : xs[n]?=some both := by simpa [hx] using hlast
      have hget : xs[n]=both := by
        rw [List.getElem?_eq_getElem (by omega)] at he
        exact Option.some.inj he
      have htake:=List.take_succ_eq_append_getElem (l:=xs) (i:=n) (by omega)
      rw [List.take_of_length_le (by omega),hget] at htake
      have hdrop : xs.dropLast=xs.take n := by rw [List.dropLast_eq_take,hxlen];simp
      simp [hdrop,←htake]
  right_inv x := by apply Subtype.ext; simp [extremeToMask,maskToExtreme]

theorem profile_extreme_card (n : Nat) :
    Fintype.card (ProfileFiber (n+2) 0 (n+1))=catalan (n+1) := by
  rw [← Fintype.card_congr (maskFiberEquiv (n+2) 0 (n+1)),Fintype.card_congr (extremeMaskEquiv n),card_all]

end
end ATG.PaperIIICatalan

#print axioms ATG.PaperIIICatalan.good_cons_both
#print axioms ATG.PaperIIICatalan.good_snoc_both
#print axioms ATG.PaperIIICatalan.extreme_first_both
#print axioms ATG.PaperIIICatalan.extreme_last_both
#print axioms ATG.PaperIIICatalan.profile_extreme_card
