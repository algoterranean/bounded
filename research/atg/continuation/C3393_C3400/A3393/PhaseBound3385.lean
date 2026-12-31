import DynamicBound3385
namespace ATG.PAResearch.A3385
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.D3372 ATG.PAResearch.D3364
open ATG.PAResearch.D3380 ATG.PAResearch.D3356 ATG.PAResearch.NativeDynamic2957
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 10000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" q => affineI3356 A P (1018433,72) q

def DestOK (ρ:A.Env)(f:DFormula):Prop:=feval E ρ f→leP A (ρ 0) (A.succ (Q (ρ 8)))
include P in
theorem liveLe (ρ:A.Env)(d:A.α)(h:ltP A d (Q (ρ 8))):leP A d (A.succ (Q (ρ 8))):=by
  exact le_trans A C _ _ _ (lt_le A _ _ h) (lt_le A _ _ ((lt_succ_le A C _ _).mpr (le_refl A C _)))
include P in
theorem leafDest (ρ:A.Env)(d:PATerm)(w v m0 m1:Nat)(h:leP A (teval E ρ d) (A.succ (Q (ρ 8)))):
    DestOK A P ρ (outD3364 d w v m0 m1):=by
  intro hv
  rw [(outExact3364 A P _ _ _ _ _ _).mp hv |>.1]
  exact h
include P in
theorem leafLive (ρ:A.Env)(d:PATerm)(w v m0 m1:Nat)(h:ltP A (teval E ρ d) (Q (ρ 8))):
    DestOK A P ρ (outD3364 d w v m0 m1):=leafDest A P ρ d w v m0 m1 (liveLe A P ρ _ h)
include P in
theorem leafTerm (ρ:A.Env)(s w v m0 m1:Nat)(hs:s<2):DestOK A P ρ (outD3364 (termSign s) w v m0 m1):=
  leafDest A P ρ _ _ _ _ _ (termBound A P ρ s hs)
include P in
theorem leafClear (ρ:A.Env)(i s g w v m0 m1:Nat)(hi:i<2)(hs:s<3)(hg:g<2):
    DestOK A P ρ (outD3364 (clearT i s g) w v m0 m1):=
  leafLive A P ρ _ _ _ _ _ (clearBound A P ρ ⟨i,hi⟩ ⟨s,hs⟩ ⟨g,hg⟩)
include P in
theorem leafQrew (ρ:A.Env)(g w v m0 m1:Nat)(hg:g<2):DestOK A P ρ (outD3364 (qrewT g) w v m0 m1):=
  leafLive A P ρ _ _ _ _ _ (qrewBound A P ρ ⟨g,hg⟩)
include P in
theorem leafIndex (ρ:A.Env)(s w v m0 m1:Nat)(d:PATerm)(hs:s<3)(hd:ltP A (teval E ρ d) (ρ 8)):
    DestOK A P ρ (outD3364 (indexT3364 s 1 qT d) w v m0 m1):=
  leafLive A P ρ _ _ _ _ _ (indexLiveBound A P ρ ⟨s,hs⟩ d hd)
include P in
theorem leafArr (ρ:A.Env)(m w v m0 m1:Nat)(d:PATerm)(hm:m=0∨m=2)(hd:leP A (teval E ρ d) (A.succ (ρ 8))):
    DestOK A P ρ (outD3364 (arrT m d) w v m0 m1):=by
  rcases hm with rfl|rfl
  · exact leafLive A P ρ _ _ _ _ _ (arrSourceBound A P ρ ⟨0,by decide⟩ d hd)
  · exact leafLive A P ρ _ _ _ _ _ (arrSourceBound A P ρ ⟨1,by decide⟩ d hd)

include P in
theorem cleanupDest (ρ:A.Env)(phase s g w v:Nat)(hs:s<3)(hg:g<2):
    DestOK A P ρ (cleanupD3364 phase s g w v):=by
  unfold cleanupD3364
  split_ifs
  all_goals first | (apply leafTerm <;> omega) | (apply leafClear <;> omega) | (apply leafQrew <;> omega)

include P in
theorem arrivalDest (ρ:A.Env)(m w v:Nat):DestOK A P ρ (arrivalD3364 m w v):=by
  intro h
  unfold arrivalD3364 at h
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H] at h
  rcases h with ⟨h,hh⟩|⟨h,hh⟩|⟨h,hh⟩
  · apply leafIndex A P ρ _ _ _ _ _ pT _ h hh
    split_ifs <;> omega
  · split at hh
    · apply leafClear A P ρ 0 _ 0 _ _ _ _ (by decide) _ (by decide) hh
      split_ifs <;> omega
    · exact leafTerm A P ρ 1 _ _ _ _ (by decide) hh
  · split at hh
    · apply leafClear A P ρ 0 _ 1 _ _ _ _ (by decide) _ (by decide) hh
      split_ifs <;> omega
    · exact leafTerm A P ρ 1 _ _ _ _ (by decide) hh

include P in
theorem signTermBound (ρ:A.Env)(s:Nat)(hs:s<2):
    leP A (teval E ρ (.add qT (coeffT3356 s))) (A.succ (ρ 8)):=by
  simp only [Arithmetic.teval,coeffTExact3356 A P]
  change leP A (A.add (ρ 8) (num M s)) _
  interval_cases s
  · change leP A (A.add (ρ 8) A.zero) _
    rw [(C).add0]
    exact lt_le A _ _ ((lt_succ_le A C _ _).mpr (le_refl A C _))
  · rw [numSucc2973 A P 0,(C).addS,show num M 0=A.zero by rfl,(C).add0]
    exact le_refl A C _

include P in
theorem finishDest (ρ:A.Env)(s w v m:Nat)(hs:s<3)(hm:m<3):DestOK A P ρ (finishCase s w v m):=by
  intro h
  unfold finishCase at h
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval,Arithmetic.dlt_eval E H] at h
  rcases h with ⟨h,hh⟩|⟨h,hh⟩|⟨h,hh⟩
  · split at hh
    · apply leafArr A P ρ m _ _ _ _ zT _ _ hh
      · rename_i hmove
        by_contra hn
        have hm1:m=1:=by omega
        simp [hm1] at hmove
      · exact le_trans A C _ _ _ (lt_le A _ _ h) (lt_le A _ _ ((lt_succ_le A C _ _).mpr (le_refl A C _)))
    · exact leafIndex A P ρ s _ _ _ _ zT hs h hh
  · split at hh
    · apply leafArr A P ρ m _ _ _ _ (.add qT (coeffT3356 0)) _ (signTermBound A P ρ 0 (by decide)) hh
      rename_i hmove
      by_contra hn
      have hm1:m=1:=by omega
      simp [hm1] at hmove
    · split at hh
      · exact leafClear A P ρ 0 s 0 _ _ _ _ (by decide) hs (by decide) hh
      · exact leafTerm A P ρ 1 _ _ _ _ (by decide) hh
  · split at hh
    · apply leafArr A P ρ m _ _ _ _ (.add qT (coeffT3356 1)) _ (signTermBound A P ρ 1 (by decide)) hh
      rename_i hmove
      by_contra hn
      have hm1:m=1:=by omega
      simp [hm1] at hmove
    · split at hh
      · exact leafClear A P ρ 0 s 1 _ _ _ _ (by decide) hs (by decide) hh
      · exact leafTerm A P ρ 1 _ _ _ _ (by decide) hh

#print axioms leafDest
#print axioms leafLive
#print axioms cleanupDest
#print axioms arrivalDest
#print axioms finishDest
end ATG.PAResearch.A3385
