import AdvancePrefix3149
import ZeroAssignment3053
import AssignmentCarry2941
import CarryPrefix2949
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C
local notation "I" => expanded_induction A C

include P in
theorem bitBeyond3157(x k:A.α)(hk:leP A ((M).length x) k):¬(M).bit k x:=by
  intro hb
  change ∃y,divRel E Q x k y∧(E).rem y (twoA A)=oneA A at hb
  obtain ⟨y,hy,hr⟩:=hb
  have he:y=A.zero:=div_internal_unique E H I Q _ _ _ _ hy (length_le_div_zero A P x k hk)
  rw [he,rem_zero_two A P] at hr
  exact (C).noZero _ hr.symm

-- Overflow cannot happen at a nonterminal marked assignment.
include P in
theorem allOnesLast3157(n p r x:A.α)
    (hp:PowGraph A P (twoA A) n p)(hr:PowGraph A P (twoA A) (A.succ n) r)
    (hlen:(M).length x=A.succ n)(hones:lowerOnes2941 A P x n):
    A.succ x=r:=by
  have hx:leP A p x∧ltP A x r:=(markedAssignmentRange2941 A P x n p r hp hr).mp hlen
  rcases (le_lt_or_eq A C _ _).mp ((succ_le_lt A C _ _).mpr hx.2) with hlt|he
  · have hlow:leP A p (A.succ x):=le_trans A C _ _ _ hx.1 (lt_le A _ _ (lt_self_succ A C _))
    have hl':(M).length (A.succ x)=A.succ n:=(markedAssignmentRange2941 A P _ n p r hp hr).mpr ⟨hlow,hlt⟩
    have hmarker:lowerOnes2941 A P x (A.succ n):=by
      intro j hj
      rcases (lt_succ_cases A C _ _).mp hj with h|he
      · exact hones j h
      · subst j;exact actual_last_bit A P x n hlen
    have hb:(M).bit (A.succ n) (A.succ x):=(actualRipple2941 A P (A.succ n) x).mpr (Or.inr ⟨bitBeyond3157 A P x _ (hlen.symm ▸ le_refl A C _),hmarker⟩)
    exact False.elim (bitBeyond3157 A P (A.succ x) _ (hl'.symm ▸ le_refl A C _) hb)
  · exact he

-- The genuine all-false initialized marked assignment has numeric
-- value 2^n. If larger, its predecessor remains marked at same width,
-- and the first-zero ripple necessarily creates a nonzero low bit.
include P in
theorem zeroAssignmentValue3157(n p r x:A.α)
    (hp:PowGraph A P (twoA A) n p)(hr:PowGraph A P (twoA A) (A.succ n) r)
    (hlen:(M).length x=A.succ n)(hz:∀j,ltP A j n→¬(M).bit j x):x=p:=by
  have hx:leP A p x∧ltP A x r:=(markedAssignmentRange2941 A P x n p r hp hr).mp hlen
  rcases (le_lt_or_eq A C _ _).mp hx.1 with hlt|he
  · obtain ⟨d,hd⟩:=hlt
    let y:=A.add p d
    have he:A.succ y=x:=by dsimp [y];rw [←(C).addS];exact hd
    have hylo:leP A p y:=add_ge_left A _ _
    have hyhi:ltP A y r:=lt_trans A C _ _ _ (he ▸ lt_self_succ A C y) hx.2
    have hyl:(M).length y=A.succ n:=(markedAssignmentRange2941 A P y n p r hp hr).mpr ⟨hylo,hyhi⟩
    obtain ⟨cut,hcut,hlow,hcase⟩:=firstZero2949 A P y n
    rcases (le_lt_or_eq A C _ _).mp hcut with hlt|heq
    · have hzero:¬(M).bit cut y:=hcase.resolve_left (fun h=>ATG.PAResearch.L2525.lt_irrefl A C _ (h ▸ hlt))
      have hb:(M).bit cut (A.succ y):=(actualRipple2941 A P cut y).mpr (Or.inr ⟨hzero,hlow⟩)
      rw [he] at hb
      exact False.elim (hz cut hlt hb)
    · subst cut
      have he':=allOnesLast3157 A P n p r y hp hr hyl hlow
      exact False.elim (ATG.PAResearch.L2525.lt_irrefl A C _ (he.symm.trans he' ▸ hx.2))
  · exact he.symm

-- Every nonfinal marked assignment possesses a real first-zero
-- carry cut, suitable for advancePrefix3149.
include P in
theorem nonfinalCut3157(n p r x:A.α)
    (hp:PowGraph A P (twoA A) n p)(hr:PowGraph A P (twoA A) (A.succ n) r)
    (hlen:(M).length x=A.succ n)(hn:ltP A (A.succ x) r):
    ∃cut,ltP A cut n∧lowerOnes2941 A P x cut∧¬(M).bit cut x:=by
  obtain ⟨cut,hcut,hlow,hcase⟩:=firstZero2949 A P x n
  rcases (le_lt_or_eq A C _ _).mp hcut with hlt|heq
  · exact ⟨cut,hlt,hlow,hcase.resolve_left (fun h=>ATG.PAResearch.L2525.lt_irrefl A C _ (h ▸ hlt))⟩
  · subst cut
    rw [allOnesLast3157 A P n p r x hp hr hlen hlow] at hn
    exact False.elim (ATG.PAResearch.L2525.lt_irrefl A C _ hn)

#print axioms bitBeyond3157
#print axioms allOnesLast3157
#print axioms zeroAssignmentValue3157
#print axioms nonfinalCut3157
end ATG.PAResearch.L2781
