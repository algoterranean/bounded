import PhaseUniq3109
namespace ATG.PAResearch.L2781
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.NativeDynamic2957
set_option maxHeartbeats 5000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "three" => num M 3

noncomputable def litS3109(r0:A.α):A.α:=A.add r0 three
noncomputable def litE3109(r0 a:A.α):A.α:=A.add (litS3109 A P r0) (A.mul three (A.succ a))
noncomputable def litR3109(r0 a:A.α):A.α:=A.add (litE3109 A P r0 a) three
noncomputable def litFinish3109(r0 a:A.α):A.α:=A.add (litR3109 A P r0 a) (A.succ a)

include P in
theorem strokeRowBounds3109(p s h row r0 j a lb k:A.α)(hk:leP A k a)
    (g:phaseGraph3101 A p s h row (A.add (litS3109 A P r0) (A.mul three k))
      (A.add (A.add (A.succ j) three) (A.mul three k)) lb k (num M 2) (num M 5)):
    leP A (litS3109 A P r0) row∧ltP A row (litE3109 A P r0 a):=by
  obtain ⟨hl,hu⟩:=phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ g
  have hks:leP A (A.succ k) (A.succ a):=by obtain ⟨d,hd⟩:=hk;exact ⟨d,by rw [succ_add A C,hd]⟩
  have hm:=mul_mono_left A C _ _ three hks
  rw [(C).mulS] at hm
  have hu':ltP A row (A.add (litS3109 A P r0) (A.add (A.mul three k) three)):=by
    rw [←add_assoc A C];exact hu
  exact ⟨le_trans A C _ _ _ (add_ge_left A _ _) hl,lt_le_trans A C _ _ _ hu' (add_mono_left A C _ _ _ hm)⟩

include P in
theorem literalPhaseBounds3109(p s h row r0 j a cb lb rs:A.α)
    (g:literalPhaseRel3101 A P p s h row r0 j a cb lb rs):
    leP A r0 row∧ltP A row (litFinish3109 A P r0 a):=by
  let S:=litS3109 A P r0
  let E:=litE3109 A P r0 a
  let R:=litR3109 A P r0 a
  let T:=litFinish3109 A P r0 a
  have h0S:leP A r0 S:=add_ge_left A _ _
  have hSE:leP A S E:=add_ge_left A _ _
  have hER:leP A E R:=add_ge_left A _ _
  have hRT:leP A R T:=add_ge_left A _ _
  rcases g with g|⟨k,hk,g⟩|g|⟨k,hkp,hrow,_,_⟩
  · obtain ⟨hl,hu⟩:=phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ g
    exact ⟨hl,lt_le_trans A C _ _ _ hu (le_trans A C _ _ _ hSE (le_trans A C _ _ _ hER hRT))⟩
  · obtain ⟨hl,hu⟩:=strokeRowBounds3109 A P p s h row r0 j a lb k hk g
    exact ⟨le_trans A C _ _ _ h0S hl,lt_le_trans A C _ _ _ hu (le_trans A C _ _ _ hER hRT)⟩
  · obtain ⟨hl,hu⟩:=phaseBounds3109 A P _ _ _ _ _ _ _ _ _ _ g
    exact ⟨le_trans A C _ _ _ h0S (le_trans A C _ _ _ hSE hl),lt_le_trans A C _ _ _ hu hRT⟩
  · have hka:leP A k a:=⟨p,hkp⟩
    have hk:ltP A k (A.succ a):=(lt_succ_le A C _ _).mpr hka
    rw [hrow]
    exact ⟨le_trans A C _ _ _ h0S (le_trans A C _ _ _ hSE (le_trans A C _ _ _ hER (add_ge_left A _ _))),
      add_lt_mono_left A C _ _ R hk⟩

-- Within stroke band uniqueness: the quotient and remainder of the
-- physical elapsed row modulo three determine exact stroke index and
-- phase, including nonstandard internal elapsed rows.
include P in
theorem strokePhaseUnique3109(p s h p' s' h' row r0 j a lb k k':A.α)
    (g:phaseGraph3101 A p s h row (A.add (litS3109 A P r0) (A.mul three k))
      (A.add (A.add (A.succ j) three) (A.mul three k)) lb k (num M 2) (num M 5))
    (g':phaseGraph3101 A p' s' h' row (A.add (litS3109 A P r0) (A.mul three k'))
      (A.add (A.add (A.succ j) three) (A.mul three k')) lb k' (num M 2) (num M 5)):
    p=p'∧s=s'∧h=h':=by
  obtain ⟨r,hr,he,_,_,_⟩:=(phaseTag3109 A P _ _ _ _ _ _ _ _ _ _).mp g
  obtain ⟨r',hr',he',_,_,_⟩:=(phaseTag3109 A P _ _ _ _ _ _ _ _ _ _).mp g'
  rw [add_assoc A C] at he he'
  have heq:strokeIndex3069 A P k (num M r)=strokeIndex3069 A P k' (num M r'):=add_cancel_left A C _ _ _ (he.symm.trans he')
  have hlt(k:Nat)(hk:k<3):ltP A (num M k) three:=by
    rw [numSucc2973 A P 2];exact (lt_succ_le A C _ _).mpr (numMono2965 A P _ _ (by omega))
  obtain ⟨rfl,_⟩:=strokeIndexInj3069 A P _ _ _ _ (hlt r hr) (hlt r' hr') heq
  exact phaseUnique3109 A P _ _ _ _ _ _ _ _ _ _ _ _ _ g g'

#print axioms strokeRowBounds3109
#print axioms literalPhaseBounds3109
#print axioms strokePhaseUnique3109
end ATG.PAResearch.L2781
