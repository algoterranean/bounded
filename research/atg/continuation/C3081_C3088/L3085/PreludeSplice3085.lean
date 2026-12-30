import PreludeGrid3085
import ScheduleGrid3085
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.NativeSATCode
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "q" => num M 66
local notation "b" => num M 7
local notation "codeW" => embedWord2973 A nativeWord

noncomputable def parserStart3085(n:A.α):A.α:=A.add (A.add (A.succ (A.succ n)) (A.succ n)) (A.succ (A.succ n))

-- Connect arbitrary actual parser tail with full initialization,
-- retaining every prelude frame, not only its last configuration.
include P in
theorem splicePreludeFrames3085(n T x F W1:A.α)
    (hcomplete:leP A (parserStart3085 A n) T)
    (hfirst:RowFrame3021 A P q b n T x W1 (parserStart3085 A n) (oneA A) (num M (base 0)) A.zero A.zero):
    ∃W,Eval M (fun i=>num M (nativeStaticNums2981 i)) (fun j=>if j=0 then codeW else W) (staticFormula .decision)∧
      (∀u:Nat,u<476→((M).bit (num M u) W↔nativeRankMarked2981.getD u false=true))∧PreludeFrames3085 A P n T x W∧
      ∀i y h s p cursor,leP A i T→leP A (parserStart3085 A n) i→
        RowFrame3021 A P q b n T y W1 i h s p cursor→RowFrame3021 A P q b n T y W i h s p cursor:=by
  let R:=A.succ (A.succ n)
  let S:=A.add R (A.succ n)
  let B:=parserStart3085 A n
  obtain ⟨W0,_,hr0,f⟩:=preludeGrid3085 A P n T x F hcomplete
  obtain ⟨W,_,hstat,hr,lscan,lrow,r⟩:=splicePrelude3061 A P n T B W0 W1 hr0
  have hSR:leP A R S:=add_ge_left A _ _
  have hSB:ltP A S B:=by
    have hp:ltP A A.zero (A.succ (A.succ n)):=succ_pos A C _
    have h:=add_lt_mono_left A C _ _ S hp
    rw [(C).add0] at h
    exact h
  have hl(i:A.α)(hi:ltP A i B):leP A i T:=le_trans A C _ _ _ (lt_le A _ _ hi) hcomplete
  have zeroB:ltP A A.zero B:=lt_le_trans A C _ _ _ (succ_pos A C (A.succ n)) (le_trans A C _ _ _ hSR (lt_le A _ _ hSB))
  have scanB(j:A.α)(hj:leP A j n):ltP A (A.succ j) B:=by
    have hs:leP A (A.succ j) (A.succ n):=by obtain ⟨u,hu⟩:=hj;exact ⟨u,by rw [succ_add A C,hu]⟩
    exact lt_le_trans A C _ _ _ ((lt_succ_le A C _ _).mpr hs) (le_trans A C _ _ _ hSR (lt_le A _ _ hSB))
  refine ⟨W,hstat,hr,?_,r⟩
  refine ⟨lscan _ _ _ _ _ (hl _ zeroB) zeroB f.init,?_,?_,?_,r _ _ _ _ _ _ hcomplete (le_refl A C _) hfirst⟩
  · intro j hj
    exact lscan _ _ _ _ _ (hl _ (scanB j hj)) (scanB j hj) (f.scan j hj)
  · intro k p hk he
    have hlt:ltP A (A.add R k) B:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ R ((lt_succ_le A C _ _).mpr hk)) hSB
    exact lrow _ _ _ _ _ _ (hl _ hlt) hlt (f.rewind k p hk he)
  · intro k p hk he
    have hkb:leP A k (A.succ n):=⟨p,he⟩
    have hlt:ltP A (A.add S k) B:=add_lt_mono_left A C _ _ S ((lt_succ_le A C _ _).mpr hkb)
    exact lrow _ _ _ _ _ _ (hl _ hlt) hlt (f.reset k p hk he)

#print axioms splicePreludeFrames3085
end ATG.PAResearch.L2781
