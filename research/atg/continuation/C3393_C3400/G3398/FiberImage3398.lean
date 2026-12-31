import Mathlib.Data.Finset.Card
namespace FiberImage3398
open Finset
variable {H Q W : Type} [DecidableEq H] [DecidableEq Q]

theorem pinNonempty (fiber : Finset H) (next : H→Q)
    (q:Q)(hq:q∈fiber.image next) :
    (fiber.filter (fun h=>next h=q)).Nonempty := by
  obtain ⟨h,hm,he⟩:=Finset.mem_image.mp hq
  exact ⟨h,Finset.mem_filter.mpr ⟨hm,he⟩⟩

theorem pinKeeps (fiber : Finset H)(next : H→Q)(prior : H→Prop)
    (hp:∀h∈fiber,prior h)(q:Q) :
    ∀h∈fiber.filter (fun h=>next h=q),prior h ∧ next h=q := by
  intro h hh
  exact ⟨hp h (Finset.mem_filter.mp hh).1,(Finset.mem_filter.mp hh).2⟩

theorem exactJointImage (fiber : Finset H) (next : H→Q) (offered : Finset Q)
    (hs:offered ⊆ fiber.image next)
    (hc:offered.card=(fiber.image next).card)
    (q:Q)(hq:q∈offered) :
    ∃h∈fiber,next h=q := by
  have he:=Finset.eq_of_subset_of_card_le hs (by rw [hc])
  rw [he] at hq
  exact Finset.mem_image.mp hq

-- Existence of a whole coherent prefix is preserved by pinning only its
-- next query, not by picking independent projections of witness fields.
theorem extendFiber (valid : H→Prop) (accept : H→W→Prop)
    (hinit:∃h,valid h) (hext:∀h,valid h→∃w,accept h w):
    ∃p:H×W,valid p.1 ∧ accept p.1 p.2 := by
  obtain ⟨h,hh⟩:=hinit
  obtain ⟨w,hw⟩:=hext h hh
  exact ⟨(h,w),hh,hw⟩

theorem pinExtendedFiber (valid : H→Prop) (accept : H→W→Prop)
    (next : H×W→Q) (q:Q)
    (hq:∃p:H×W, valid p.1 ∧ accept p.1 p.2 ∧ next p=q) :
    ∃h w,valid h ∧ accept h w ∧ next (h,w)=q := by
  rcases hq with ⟨⟨h,w⟩,hh,hw,hq⟩
  exact ⟨h,w,hh,hw,hq⟩

theorem finalCoherence {Reply : Type} (good : Nat→Reply→Prop)
    (responses : Nat→Reply) (r:Nat)
    (h:∀i<r,good i (responses i)):
    ¬(∃i,i<r∧¬good i (responses i)) := by
  rintro ⟨i,hi,hn⟩
  exact hn (h i hi)

#print axioms pinNonempty
#print axioms pinKeeps
#print axioms exactJointImage
#print axioms extendFiber
#print axioms pinExtendedFiber
#print axioms finalCoherence
end FiberImage3398
