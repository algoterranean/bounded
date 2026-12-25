import PaperIPMMIncidence

/-! Exact finite extension count for a partial matching: fixing m
injective source/destination pairs leaves precisely (N-m)! completions.
This is used layer-by-layer when separated partial paths are completed. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false

variable {α : Type} [Fintype α] {N : Nat}

def InRange (f : α ↪ Fin N) := {x : Fin N // x∈Set.range f}
def Outside (f : α ↪ Fin N) := {x : Fin N // x∉Set.range f}
instance (f : α ↪ Fin N) : Fintype (InRange f) := by unfold InRange;infer_instance
instance (f : α ↪ Fin N) : Fintype (Outside f) := by unfold Outside;infer_instance

def rangeEquiv (f : α ↪ Fin N) : α ≃ InRange f := Equiv.ofInjective f f.injective

def rangeMap (f g : α ↪ Fin N) : InRange f ≃ InRange g := (rangeEquiv f).symm.trans (rangeEquiv g)

def splitRange (f : α ↪ Fin N) : InRange f ⊕ Outside f ≃ Fin N := Equiv.sumCompl (fun x=>x∈Set.range f)

theorem outside_card (f : α ↪ Fin N) : Fintype.card (Outside f)=N-Fintype.card α := by
  have h := Fintype.card_congr (splitRange f)
  rw [Fintype.card_sum,Fintype.card_fin,←Fintype.card_congr (rangeEquiv f)] at h
  omega

def PartialPerm (f g : α ↪ Fin N) := {P : Equiv.Perm (Fin N) // ∀ a,P (f a)=g a}
instance (f g : α ↪ Fin N) : Fintype (PartialPerm f g) := by unfold PartialPerm;infer_instance

def fillPartial (f g : α ↪ Fin N) (e : Outside f ≃ Outside g) : Equiv.Perm (Fin N) :=
  ((splitRange f).symm.trans (Equiv.sumCongr (rangeMap f g) e)).trans (splitRange g)

theorem fillPartial_inside (f g : α ↪ Fin N) (e : Outside f ≃ Outside g) (a : α) :
    fillPartial f g e (f a)=g a := by
  let x:InRange f:=rangeEquiv f a
  have hx:(splitRange f).symm (f a)=Sum.inl x := by
    apply (splitRange f).injective
    rw [Equiv.apply_symm_apply];rfl
  unfold fillPartial
  change splitRange g (Equiv.sumCongr (rangeMap f g) e ((splitRange f).symm (f a)))=_
  rw [hx]
  change ((rangeMap f g (rangeEquiv f a)).val)=g a
  simp [rangeMap,rangeEquiv]
  rfl

theorem fillPartial_outside (f g : α ↪ Fin N) (e : Outside f ≃ Outside g) (a : Outside f) :
    fillPartial f g e a.val=(e a).val := by
  have hx:(splitRange f).symm a.val=Sum.inr a := by
    apply (splitRange f).injective
    rw [Equiv.apply_symm_apply];rfl
  unfold fillPartial
  change splitRange g (Equiv.sumCongr (rangeMap f g) e ((splitRange f).symm a.val))=_
  rw [hx];rfl

theorem partial_outside (f g : α ↪ Fin N) (P : PartialPerm f g) (v : Outside f) : P.val v.val∉Set.range g := by
  rintro ⟨a,ha⟩
  have he := (P.val.injective ((P.property a).trans ha))
  exact v.property ⟨a,he⟩

theorem partial_outside_inv (f g : α ↪ Fin N) (P : PartialPerm f g) (v : Outside g) : P.val.symm v.val∉Set.range f := by
  rintro ⟨a,ha⟩
  have hh:=P.property a
  rw [ha,Equiv.apply_symm_apply] at hh
  exact v.property ⟨a,hh.symm⟩

def outsidePart (f g : α ↪ Fin N) (P : PartialPerm f g) : Outside f ≃ Outside g where
  toFun v:=⟨P.val v.val,partial_outside f g P v⟩
  invFun v:=⟨P.val.symm v.val,partial_outside_inv f g P v⟩
  left_inv v:=Subtype.ext (Equiv.symm_apply_apply _ _)
  right_inv v:=Subtype.ext (Equiv.apply_symm_apply _ _)

def partialEquiv (f g : α ↪ Fin N) : (Outside f ≃ Outside g) ≃ PartialPerm f g where
  toFun e:=⟨fillPartial f g e,fillPartial_inside f g e⟩
  invFun:=outsidePart f g
  left_inv e:=by
    apply Equiv.ext;intro v;apply Subtype.ext
    exact fillPartial_outside f g e v
  right_inv P:=by
    apply Subtype.ext;apply Equiv.ext;intro v
    by_cases h:v∈Set.range f
    · obtain ⟨a,rfl⟩:=h
      exact (fillPartial_inside f g (outsidePart f g P) a).trans (P.property a).symm
    · exact fillPartial_outside f g (outsidePart f g P) ⟨v,h⟩

theorem partial_perm_count (f g : α ↪ Fin N) :
    Fintype.card (PartialPerm f g)=(N-Fintype.card α).factorial := by
  rw [←Fintype.card_congr (partialEquiv f g)]
  let e : Outside f ≃ Outside g := Fintype.equivOfCardEq (by rw [outside_card,outside_card])
  rw [Fintype.card_equiv e,outside_card]

#print axioms outside_card
#print axioms fillPartial_inside
#print axioms fillPartial_outside
#print axioms partial_outside
#print axioms partial_outside_inv
#print axioms partial_perm_count
end
end PaperI.PMM
