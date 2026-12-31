import QuerySlice3443
import AppendPreserve3447
namespace ATG.PAResearch.Z3443
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387
open ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.A3425 ATG.PAResearch.D3428
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
open scoped Classical
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

-- A marked word concatenates the actual raw prefix F and actual appended
-- bit block B; the original F marker is *not* copied into the concatenation.
def MarkedConcat3443(k a F B V:A.α):Prop:=
  (M).length V=A.succ (A.add k a)∧(M).bit (A.add k a) V∧
  (∀i,ltP A i k→((M).bit i V↔(M).bit i F))∧
  (∀i,ltP A i a→((M).bit (A.add k i) V↔(M).bit i B))

include P in
theorem markedConcatUnique3443(k a F B U V:A.α)
    (hu:MarkedConcat3443 A P k a F B U)(hv:MarkedConcat3443 A P k a F B V):U=V:=by
  apply markedReadbackUnique3428 A P (A.add k a) U V hu.1 hv.1
  intro j hj
  by_cases h:ltP A j k
  · exact (hu.2.2.1 j h).trans (hv.2.2.1 j h).symm
  · obtain ⟨i,hi⟩:=not_lt_le A C _ _ h
    have hlt:ltP A i a:=by
      rw [←hi] at hj
      rcases hj with ⟨d,hd⟩
      exact ⟨d,add_cancel_left A C _ _ k (by rwa [add_assoc A C] at hd)⟩
    rw [←hi]
    exact (hu.2.2.2 i hlt).trans (hv.2.2.2 i hlt).symm

include P in
theorem appendedQueryRead3443(q b n T row s ip h0 h1 mx k F c r a B out W:A.α)
    (hr:leP A r mx)(hpay:leP A (A.add (appendBase3447 A mx k) a) T)
    (hf:AppendFrame A P q b n T row s ip h0 h1 mx k F c r a B (oneA A) out W):
    ∃V,QuerySlice3443 A P q b n T row mx (A.add k a) W V∧MarkedConcat3443 A P k a F B V∧
      ∀U,MarkedConcat3443 A P k a F B U→U=V:=by
  obtain ⟨V,hv⟩:=actualQuerySlice3443 A P q b n T row mx (A.add k a) W
  obtain ⟨_,hF,hB,_⟩:=appendFullTape3447 A P q b n T row s ip h0 h1 mx k F c r a B out W hr hpay hf
  have ho:∀i,ltP A i k→((M).bit i V↔(M).bit i F):=by
    intro i hi
    have hlt:=lt_le_trans A C _ _ _ hi (add_ge_left A k a)
    apply (hv.2.2 i hlt).trans
    have hp:=hF i hi
    by_cases hb:(M).bit i F
    · rw [if_pos hb] at hp
      exact ⟨fun _=>hb,fun _=>(tritLow3443 A P W _ true hp).mpr rfl⟩
    · rw [if_neg hb] at hp
      exact ⟨fun h=>False.elim (Bool.noConfusion ((tritLow3443 A P W _ false hp).mp h)),fun h=>False.elim (hb h)⟩
  have ha:∀i,ltP A i a→((M).bit (A.add k i) V↔(M).bit i B):=by
    intro i hi
    have hh:=hv.2.2 (A.add k i) (add_lt_mono_left A C _ _ _ hi)
    rw [←add_assoc A C] at hh
    apply hh.trans
    have hp:=hB i hi
    by_cases hb:(M).bit i B
    · rw [if_pos hb] at hp
      exact ⟨fun _=>hb,fun _=>(tritLow3443 A P W _ true hp).mpr rfl⟩
    · rw [if_neg hb] at hp
      exact ⟨fun h=>False.elim (Bool.noConfusion ((tritLow3443 A P W _ false hp).mp h)),fun h=>False.elim (hb h)⟩
  have hcat:MarkedConcat3443 A P k a F B V:=⟨hv.1,hv.2.1,ho,ha⟩
  exact ⟨V,hv,hcat,fun U hu=>markedConcatUnique3443 A P k a F B U V hu hcat⟩

#print axioms markedConcatUnique3443
#print axioms appendedQueryRead3443
end ATG.PAResearch.Z3443
