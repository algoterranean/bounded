import LiteralBounds3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
set_option maxHeartbeats 6000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3

-- Every internal physical time in the half-open interval is a
-- unique phase band candidate; the stroke band uses actual PA
-- quotient/remainder, not host Nat iteration.
include P in
theorem literalPhaseCover3109(row r0 j a cb lb rs:A.α)
    (hlo:leP A r0 row)(hhi:ltP A row (litFinish3109 A P r0 a)):
    ∃p s h,literalPhaseRel3101 A P p s h row r0 j a cb lb rs:=by
  let S:=litS3109 A P r0
  let E:=litE3109 A P r0 a
  let R:=litR3109 A P r0 a
  by_cases hS:ltP A row S
  · obtain ⟨p,s,h,hg⟩:=phaseCover3109 A P row r0 (A.succ j) cb A.zero (num M 1) (num M 4) hlo hS
    exact ⟨p,s,h,Or.inl hg⟩
  · have hs:=not_lt_le A C _ _ hS
    by_cases hE:ltP A row E
    · obtain ⟨d,hd⟩:=hs
      have hdt:ltP A d (A.mul three (A.succ a)):=add_lt_cancel_left A C _ _ S (hd.symm ▸ hE)
      have h3:ltP A A.zero three:=by rw [numSucc2973 A P 2];exact succ_pos A C _
      obtain ⟨k,r,hdiv,hrem⟩:=div_exists A C d three h3
      have hk:leP A k a:=by
        apply (lt_succ_le A C _ _).mp
        by_cases hn:ltP A k (A.succ a)
        · exact hn
        · have hmul:=mul_mono_left A C _ _ three (not_lt_le A C _ _ hn)
          have hue:leP A (A.mul three k) d:=hdiv.symm ▸ add_ge_left A _ _
          exact False.elim (lt_not_le A C _ _ hdt (le_trans A C _ _ _ hmul hue))
      have hr0:row=A.add (A.add S (A.mul three k)) r:=by rw [←hd,hdiv,add_assoc A C]
      have hband0:leP A (A.add S (A.mul three k)) row:=hr0.symm ▸ add_ge_left A _ _
      have hband1:ltP A row (A.add (A.add S (A.mul three k)) three):=hr0.symm ▸ add_lt_mono_left A C _ _ _ hrem
      obtain ⟨p,s,h,hg⟩:=phaseCover3109 A P row (A.add S (A.mul three k))
        (A.add (A.add (A.succ j) three) (A.mul three k)) lb k (num M 2) (num M 5) hband0 hband1
      exact ⟨p,s,h,Or.inr (Or.inl ⟨k,hk,hg⟩)⟩
    · have he:=not_lt_le A C _ _ hE
      by_cases hR:ltP A row R
      · obtain ⟨p,s,h,hg⟩:=phaseCover3109 A P row E (A.add (A.add (A.succ j) three) (A.mul three (A.succ a)))
          lb (A.succ a) (num M 2) (num M 5) he hR
        exact ⟨p,s,h,Or.inr (Or.inr (Or.inl hg))⟩
      · obtain ⟨k,hk⟩:=not_lt_le A C _ _ hR
        have hka:leP A k a:=(lt_succ_le A C _ _).mp (add_lt_cancel_left A C _ _ R (hk.symm ▸ hhi))
        obtain ⟨p,hp⟩:=hka
        exact ⟨p,rs,A.add (A.add (A.add (A.succ j) three) (A.mul three (A.succ a))) three,
          Or.inr (Or.inr (Or.inr ⟨k,hp,hk.symm,rfl,rfl⟩))⟩

#print axioms literalPhaseCover3109
end ATG.PAResearch.L2781
