import HalfShift2549
namespace ATG.PAResearch.L2549
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0
local notation "Q" => expanded_half A C0
local notation "M" => actual_PA_words A P

def prependBit (x r:A.α) : A.α := A.add (A.mul (twoA A) x) r

include P in
theorem prepend_graph (x r:A.α) (hr:r=A.zero∨r=oneA A) :
    DivRel A (prependBit A x r) (twoA A) x r := by
  refine ⟨rfl,?_⟩
  rcases hr with rfl|rfl
  · exact succ_pos A C0 _
  · exact lt_self_succ A C0 _

theorem prepend_half (x r:A.α) (hr:r=A.zero∨r=oneA A) :
    (Q).half (prependBit A x r)=x :=
  (div_unique A C0 _ _ _ _ _ _
    (intended_div_graph A C0 _ _ (succ_pos A C0 _)) (prepend_graph A P x r hr)).1

theorem prepend_rem (x r:A.α) (hr:r=A.zero∨r=oneA A) :
    (E).rem (prependBit A x r) (twoA A)=r :=
  (div_unique A C0 _ _ _ _ _ _
    (intended_div_graph A C0 _ _ (succ_pos A C0 _)) (prepend_graph A P x r hr)).2

theorem prepend_bit_zero (x r:A.α) (hr:r=A.zero∨r=oneA A) :
    (M).bit A.zero (prependBit A x r) ↔ r=oneA A := by
  change BitRel E Q (prependBit A x r) A.zero↔_
  unfold BitRel
  constructor
  · rintro ⟨y,hy,hrem⟩
    rw [(div_at_zero A P _ _).mp hy] at hrem
    change (E).rem (prependBit A x r) (twoA A)=oneA A at hrem
    rw [prepend_rem A P x r hr] at hrem
    exact hrem
  · intro he
    exact ⟨prependBit A x r,(div_at_zero A P _ _).mpr rfl,(prepend_rem A P x r hr).trans he⟩

theorem prepend_bit_succ (x r i:A.α) (hr:r=A.zero∨r=oneA A) :
    (M).bit (A.succ i) (prependBit A x r) ↔ (M).bit i x := by
  change BitRel E Q (prependBit A x r) (A.succ i) ↔ BitRel E Q x i
  unfold BitRel
  simp only [half_shift A P,prepend_half A P x r hr]

theorem prepend_highest (x r k:A.α) (hr:r=A.zero∨r=oneA A)
    (hk:divRel E Q x k (oneA A)) :
    divRel E Q (prependBit A x r) (A.succ k) (oneA A) := by
  rw [half_shift A P,prepend_half A P _ _ hr]
  exact hk

#print axioms prepend_half
#print axioms prepend_bit_zero
#print axioms prepend_bit_succ
#print axioms prepend_highest
end ATG.PAResearch.L2549
