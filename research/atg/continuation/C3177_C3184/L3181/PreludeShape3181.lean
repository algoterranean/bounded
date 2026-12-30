import InitEOF3125
import PreludeDynamics3085
import ScanShape3181
import PreludeGrid3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 6000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7

def GoodPrefix3181(n T endp W:A.α):Prop:=
  ∀i,ltP A i endp→shapeI2997 M q b n T i W∧LiveRow3181 A P n T i W

include P in
theorem preludeShape3181(n T x W:A.α)(hroom:leP A (parserStart3085 A n) T)
    (f:PreludeFrames3085 A P n T x W):
    GoodPrefix3181 A P n T (parserStart3085 A n) W:=by
  let R:=A.succ (A.succ n)
  let S:=A.add R (A.succ n)
  have hR:leP A R (parserStart3085 A n):=le_trans A C _ _ _ (add_ge_left A _ _) (add_ge_left A _ _)
  have hn1:leP A (A.succ n) T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) (le_trans A C _ _ _ hR hroom)
  have hn:leP A n T:=le_trans A C _ _ _ (lt_le A _ _ (lt_self_succ A C _)) hn1
  have liveNum(k:Nat)(hk:k<66):ltP A (num M k) q:=by
    rw [numSucc2973 A P 65];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  have emit(i h s p:A.α)(hs:ltP A s q)(hh:leP A h (A.succ n))(hp:leP A p i)(ht:leP A i T)
      (fr:RowFrame3021 A P q b n T x W i h s p A.zero):shapeI2997 M q b n T i W∧LiveRow3181 A P n T i W:=by
    have hpt:=le_trans A C _ _ _ hp ht
    exact ⟨frameShape3021 A P q b n T x W h s i p A.zero
      (lt_le A _ _ (lt_trans A C _ _ _ hs (lt_self_succ A C _))) hh hp hpt hn fr,
      frameLive3181 A P n T x W i h s p A.zero hs hh hpt fr⟩
  intro i hi
  have hit:=lt_le A _ _ (lt_le_trans A C _ _ _ hi hroom)
  by_cases hsmall:ltP A i R
  · rcases zero_or_succ A C i with rfl|⟨j,rfl⟩
    · exact scanShapeLive3181 A P n T A.zero W A.zero A.zero A.zero A.zero (liveNum 0 (by decide))
        (zero_le A C _) (le_refl A C _) (zero_le A C _) hn (zero_le A C _) f.init
    · have hj:leP A j n:=by
        have hh:leP A (A.succ j) (A.succ n):=(lt_succ_le A C _ _).mp hsmall
        obtain ⟨d,hd⟩:=hh
        exact ⟨d,(C).inj _ _ (by rwa [succ_add A C] at hd)⟩
      exact scanShapeLive3181 A P n T j W (A.succ j) (oneA A) (A.succ j) (A.succ j) (by rw [←show num M 1=oneA A from zero_add A C _];exact liveNum 1 (by decide))
        (succMono3181 A P _ _ hj) (le_refl A C _) hit hn (le_trans A C _ _ _ hj hn) (f.scan j hj)
  · have hle:=not_lt_le A C _ _ hsmall
    by_cases hrew:ltP A i S
    · obtain ⟨k,hk⟩:=hle
      have hk':ltP A k (A.succ n):=add_lt_cancel_left A C _ _ R (hk.symm ▸ hrew)
      have hkn:leP A k n:=(lt_succ_le A C _ _).mp hk'
      obtain ⟨p,hkp⟩:=hkn
      have hpn:leP A p n:=hkp ▸ add_ge_right A C _ _
      have hpi:leP A p i:=le_trans A C p n i hpn (le_trans A C n R i (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))) ⟨k,hk⟩)
      rw [←hk] at hit hpi ⊢
      exact emit _ _ _ _ (liveNum 2 (by decide)) (le_refl A C _) hpi hit (f.rewind k p ⟨p,hkp⟩ hkp)
    · have hleS:=not_lt_le A C _ _ hrew
      obtain ⟨k,hk⟩:=hleS
      have hk':ltP A k (A.succ (A.succ n)):=add_lt_cancel_left A C _ _ S (hk.symm ▸ hi)
      obtain ⟨p,hkp⟩:=(lt_succ_le A C _ _).mp hk'
      have hp:leP A p (A.succ n):=hkp ▸ add_ge_right A C _ _
      rw [←hk] at hit ⊢
      exact emit _ _ _ _ (liveNum 3 (by decide)) hp (zero_le A C _) hit (f.reset k p (lt_le A _ _ hk') hkp)
#print axioms preludeShape3181
end ATG.PAResearch.L2781
