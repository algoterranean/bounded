import PaperIIIProfileMasks

set_option maxHeartbeats 4000000
set_option linter.unnecessarySeqFocus false
namespace ATG.PaperIIICatalan
open Finset
noncomputable section

def SlotOK (i j u : Nat) (p : Pair) : Prop :=
  (p.1=true→u≤j) ∧ (u=j→p.1=true) ∧ (p.2=true→i≤u) ∧ (u=i→p.2=true)

instance (i j u : Nat) (p : Pair) : Decidable (SlotOK i j u p) := by unfold SlotOK;infer_instance

def SlotsOK (i j u : Nat) : List Pair → Prop
  | [] => True
  | p::xs => SlotOK i j u p ∧ SlotsOK i j (u+1) xs

theorem slots_iff (i j u : Nat) (xs : List Pair) :
    SlotsOK i j u xs ↔ ∀ k p,xs[k]?=some p→SlotOK i j (u+k) p := by
  induction xs generalizing u with
  | nil => simp [SlotsOK]
  | cons p xs ih =>
    rw [SlotsOK,ih]
    constructor
    · rintro ⟨h0,h⟩ k q hh
      cases k with
      | zero => simp at hh; subst q; simpa using h0
      | succ k =>
        have he : xs[k]?=some q := by simpa using hh
        convert h k q he using 1 <;> omega
    · intro h
      exact ⟨by simpa using h 0 p (by simp),fun k q hq=>by
        convert h (k+1) q (by simpa using hq) using 1 <;> omega⟩

theorem mask_slots_iff {n i j : Nat} (hi:i<n) (hj:j<n) (x : Mask n) :
    SlotsOK i j 0 x.val ↔ MaskHasProfile x i j := by
  rw [slots_iff]
  constructor
  · intro H
    have hlen:=x.property.1
    have hri : i∈pos Prod.snd x.val := by
      rw [pos_mem,List.getElem?_eq_getElem (by omega)]
      have h:=H i x.val[i] (List.getElem?_eq_getElem (by omega))
      simpa [SlotOK] using h.2.2.2 (by simp)
    have hlj : j∈pos Prod.fst x.val := by
      rw [pos_mem,List.getElem?_eq_getElem (by omega)]
      have h:=H j x.val[j] (List.getElem?_eq_getElem (by omega))
      simpa [SlotOK] using h.2.1 (by simp)
    refine ⟨hri,hlj,?_,?_⟩
    · intro r hr
      have hb:=pos_bound Prod.snd x.val hr
      rw [pos_mem,List.getElem?_eq_getElem hb] at hr
      have h:=H r x.val[r] (List.getElem?_eq_getElem hb)
      simpa using h.2.2.1 (by simpa using hr)
    · intro l hl
      have hb:=pos_bound Prod.fst x.val hl
      rw [pos_mem,List.getElem?_eq_getElem hb] at hl
      have h:=H l x.val[l] (List.getElem?_eq_getElem hb)
      simpa using h.1 (by simpa using hl)
  · intro H k p hp
    refine ⟨?_,?_,?_,?_⟩
    · intro h
      have hh : k∈pos Prod.fst x.val := by rw [pos_mem,hp];simp [h]
      simpa using H.2.2.2 k hh
    · intro h
      have he : k=j := by omega
      subst k
      have hh:= (pos_mem Prod.fst x.val j).mp H.2.1
      simpa [hp] using hh
    · intro h
      have hh : k∈pos Prod.snd x.val := by rw [pos_mem,hp];simp [h]
      simpa using H.2.2.1 k hh
    · intro h
      have he : k=i := by omega
      subst k
      have hh:= (pos_mem Prod.snd x.val i).mp H.1
      simpa [hp] using hh

def lbit (p : Pair) : Nat := if p.1 then 1 else 0
def rbit (p : Pair) : Nat := if p.2 then 1 else 0
def stepOK (d:Nat) (p:Pair) : Prop := rbit p≤d+lbit p
instance (d:Nat) (p:Pair) : Decidable (stepOK d p) := by unfold stepOK;infer_instance
def nextBal (d:Nat) (p:Pair) : Nat := d+lbit p-rbit p

def BalGood (d:Nat) (xs : List Pair) : Prop :=
  d+lc xs=rc xs ∧ ∀ k,rc (xs.take k)≤d+lc (xs.take k)

theorem balGood_zero (xs : List Pair) : BalGood 0 xs ↔ Good xs := by simp [BalGood,Good]
theorem balGood_nil (d : Nat) : BalGood d [] ↔ d=0 := by simp [BalGood,lc,rc]

theorem lc_cons (p : Pair) (xs : List Pair) : lc (p::xs)=lbit p+lc xs := by
  rcases p with ⟨l,r⟩
  cases l <;> simp [lc,lbit,Nat.add_comm]
theorem rc_cons (p : Pair) (xs : List Pair) : rc (p::xs)=rbit p+rc xs := by
  rcases p with ⟨l,r⟩
  cases r <;> simp [rc,rbit,Nat.add_comm]

theorem balGood_cons (d:Nat) (p:Pair) (xs : List Pair) :
    BalGood d (p::xs) ↔ stepOK d p ∧ BalGood (nextBal d p) xs := by
  unfold BalGood
  rw [lc_cons,rc_cons]
  constructor
  · rintro ⟨he,hp⟩
    have hs:=hp 1
    have hstep : stepOK d p := by
      simpa [stepOK,lc_cons,rc_cons,lc,rc,lbit,rbit] using hs
    refine ⟨hstep,?_,?_⟩
    · unfold stepOK at hstep
      unfold nextBal
      omega
    · intro k
      have h:=hp (k+1)
      simp only [List.take_succ_cons,lc_cons,rc_cons] at h
      unfold stepOK at hstep
      unfold nextBal
      omega
  · rintro ⟨hstep,he,hp⟩
    unfold stepOK at hstep
    unfold nextBal at he hp
    refine ⟨by omega,?_⟩
    intro k
    cases k with
    | zero => simp [lc,rc]
    | succ k =>
      have h:=hp k
      simp only [List.take_succ_cons,lc_cons,rc_cons]
      omega

def choices (i j u d : Nat) : Finset Pair :=
  Finset.univ.filter (fun p=>SlotOK i j u p ∧ stepOK d p)

def fiberPaths (i j u : Nat) : Nat→Nat→Finset (List Pair)
  | 0,d => if d=0 then {[]} else ∅
  | m+1,d => (choices i j u d).biUnion (fun p =>
      (fiberPaths i j (u+1) m (nextBal d p)).image (List.cons p))
termination_by m _ => m

def fiberDP (i j u : Nat) : Nat→Nat→Nat
  | 0,d => if d=0 then 1 else 0
  | m+1,d => ∑ p ∈ choices i j u d,fiberDP i j (u+1) m (nextBal d p)
termination_by m _ => m

theorem paths_exact (i j u m d : Nat) (xs : List Pair) :
    xs∈fiberPaths i j u m d ↔ xs.length=m ∧ SlotsOK i j u xs ∧ BalGood d xs := by
  induction m generalizing u d xs with
  | zero =>
    cases xs <;> by_cases h:d=0 <;> simp [fiberPaths,h,SlotsOK,balGood_nil]
  | succ m ih =>
    cases xs with
    | nil => simp [fiberPaths]
    | cons p xs =>
      simp only [fiberPaths,mem_biUnion,choices,mem_filter,mem_univ,true_and,mem_image,
        List.cons.injEq,List.length_cons,Nat.succ.injEq,SlotsOK,balGood_cons]
      constructor
      · rintro ⟨q,hq,y,hy,rfl,rfl⟩
        obtain ⟨hl,hs,hb⟩:=(ih _ _ _).mp hy
        exact ⟨hl,⟨hq.1,hs⟩,hq.2,hb⟩
      · rintro ⟨hl,⟨hs,hxs⟩,hd,hb⟩
        exact ⟨p,⟨hs,hd⟩,xs,(ih _ _ _).mpr ⟨hl,hxs,hb⟩,rfl,rfl⟩

theorem fiberDP_count (i j u m d:Nat) : (fiberPaths i j u m d).card=fiberDP i j u m d := by
  induction m generalizing u d with
  | zero => by_cases h:d=0 <;> simp [fiberPaths,fiberDP,h]
  | succ m ih =>
    rw [fiberPaths,fiberDP,Finset.card_biUnion]
    · apply Finset.sum_congr rfl
      intro p hp
      rw [Finset.card_image_of_injective _ (List.cons_injective),ih]
    · intro p hp q hq hpq
      apply Finset.disjoint_left.mpr
      intro z hz hz'
      obtain ⟨x,hx,he⟩:=Finset.mem_image.mp hz
      obtain ⟨y,hy,he'⟩:=Finset.mem_image.mp hz'
      exact hpq (List.cons.inj (he.trans he'.symm)).1

def profilePathEquiv {n i j : Nat} (hi:i<n) (hj:j<n) :
    MaskFiber n i j ≃ ↥(fiberPaths i j 0 n 0) where
  toFun x := ⟨x.val.val,(paths_exact _ _ _ _ _ _).mpr
    ⟨x.val.property.1,(mask_slots_iff hi hj x.val).mpr x.property,(balGood_zero _).mpr x.val.property.2⟩⟩
  invFun x := by
    have h:=(paths_exact _ _ _ _ _ _).mp x.property
    let y : Mask n := ⟨x.val,h.1,(balGood_zero _).mp h.2.2⟩
    exact ⟨y,(mask_slots_iff hi hj y).mp h.2.1⟩
  left_inv x := Subtype.ext (Subtype.ext rfl)
  right_inv x := Subtype.ext rfl

theorem profile_DP_exact {n i j : Nat} (hi:i<n) (hj:j<n) :
    Fintype.card (ProfileFiber n i j)=fiberDP i j 0 n 0 := by
  rw [← Fintype.card_congr (maskFiberEquiv n i j),Fintype.card_congr (profilePathEquiv hi hj),
    Fintype.card_coe,fiberDP_count]

end
end ATG.PaperIIICatalan

#print axioms ATG.PaperIIICatalan.slots_iff
#print axioms ATG.PaperIIICatalan.mask_slots_iff
#print axioms ATG.PaperIIICatalan.balGood_zero
#print axioms ATG.PaperIIICatalan.balGood_nil
#print axioms ATG.PaperIIICatalan.lc_cons
#print axioms ATG.PaperIIICatalan.rc_cons
#print axioms ATG.PaperIIICatalan.balGood_cons
#print axioms ATG.PaperIIICatalan.paths_exact
#print axioms ATG.PaperIIICatalan.fiberDP_count
#print axioms ATG.PaperIIICatalan.profile_DP_exact
