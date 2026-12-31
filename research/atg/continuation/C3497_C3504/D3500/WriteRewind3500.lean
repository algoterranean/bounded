import WriteFrame3500
import RewindSweep3476
namespace ATG.PAResearch.D3500
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468 ATG.PAResearch.D3484 ATG.PAResearch.D3492
open ATG.TwoSorted
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

include P in
theorem writeRewindData3500(i p p':A.α)(r w:Nat)(hr:r<5)(hw:w<2)
    (ht:ltP A i WD.D.T)(hp:A.succ p'=p)
    (hf:wf3500 A P WD i 25 r p)(hW:WD.V (num M 0) p=num M w):
    wf3500 A P WD (sc M i) 25 r p':=by
  apply wAdvance3500 A P WD i p p' 25 25 r r w 0 ht
  · exact ⟨hr,WD.hrid⟩
  · exact ⟨hr,WD.hrid⟩
  · decide
  · omega
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,show w≠2 by omega]
  · exact Or.inl ⟨rfl,hp⟩
  · exact hf
  · exact hW

include P in
theorem writeRewindExit3500(i:A.α)(r:Nat)(hr:r<5)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 25 r A.zero)(hW:WD.V (num M 0) A.zero=num M 2):
    wf3500 A P WD (sc M i) 24 r A.zero:=by
  apply wAdvance3500 A P WD i A.zero A.zero 25 24 r r 2 1 ht
  · exact ⟨hr,WD.hrid⟩
  · exact ⟨hr,WD.hrid⟩
  · decide
  · decide
  · simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364]
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

def nextWritePhase3500(r:Nat):Fin 27:=if r<4 then 14 else 26
def nextWriteSlot3500(r:Nat):Nat:=if r<4 then r+1 else 0
include P in
theorem afterWrite3500(i:A.α)(r:Nat)(hr:r<5)(ht:ltP A i WD.D.T)
    (hf:wf3500 A P WD i 24 r A.zero)(hW:WD.V (num M 0) A.zero=num M 2):
    wf3500 A P WD (sc M i) (nextWritePhase3500 r) (nextWriteSlot3500 r) A.zero:=by
  have hs:validShape3380 A P WD.D.q (.old WD.D.side (nextWritePhase3500 r) (nextWriteSlot3500 r) WD.rid):=by
    by_cases h:r<4
    · simp only [nextWritePhase3500,nextWriteSlot3500,if_pos h];exact ⟨by change r+1<5;omega,WD.hrid⟩
    · simp only [nextWritePhase3500,nextWriteSlot3500,if_neg h];exact ⟨by decide,WD.hrid⟩
  apply wAdvance3500 A P WD i A.zero A.zero 24 (nextWritePhase3500 r) r (nextWriteSlot3500 r) 2 1 ht ⟨hr,WD.hrid⟩ hs
  · decide
  · decide
  · by_cases h:r<4 <;> simp [oldDispatch3364,WD.D.hg,Id.run,pure,Bind.bind,slotRad3364,nextWritePhase3500,nextWriteSlot3500,h]
  · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
  · exact hf
  · exact hW

-- Actual arbitrary internal rewind from post-mutation scratch head
-- to origin, with exact current patched grid and row provenance.
-- Uses the unchanged literal PA rewind formula. Then real phase24
-- dispatches next track or finish phase26.
include P in
theorem actualWriteRewind3500(start stop:A.α)(r:Nat)(hr:r<5)
    (hPaid:leP A (A.succ (A.add start (A.succ stop))) WD.D.T)
    (hf:wf3500 A P WD start 25 r stop)
    (hBinary:∀p,ltP A A.zero p→leP A p stop→WD.V (num M 0) p=A.zero∨WD.V (num M 0) p=num M 1)
    (hLeft:WD.V (num M 0) A.zero=num M 2):
    wf3500 A P WD (A.succ (A.add start (A.succ stop))) (nextWritePhase3500 r) (nextWriteSlot3500 r) A.zero:=by
  let D:=WD.D
  let Q:=scanQ3484 A P D
  let B:=scanB3484 A P D
  let st:=coreOrdinal3468 A P D.q WD.rid D.side.val 25 r
  let η:=rightEnv3468 A Q B D.n D.T start start st D.ip D.h D.k D.W stop
  have exactD(z:A.α):feval E (Arithmetic.push z η) rewindD3476↔
      (∀p,A.add p z=stop→FrozenFrame3460 A P Q B D.n D.T start (A.add start z) st D.ip p D.h D.k D.W∧
        ∀j,ltP A j D.k→((M).bit (sOutBit M Q B D.n D.T start j) D.W↔(M).bit (sOutBit M Q B D.n D.T (A.add start z) j) D.W)):=rewindExact3476 A P z Q B D.n D.T start start st D.ip D.h D.k D.W stop
  have hb:feval E (Arithmetic.push A.zero η) rewindD3476:=by
    apply (exactD _).mpr;intro p hp
    rw [(C).add0] at hp
    subst p
    rw [(C).add0]
    exact ⟨frameToFrozen3468 A P Q B D.n D.T start start st D.ip st D.ip stop D.h D.k D.W _ WD.V hf.1 hf.1 hf.2.1,fun _ _=>Iff.rfl⟩
  have hend:ltP A (A.add start (A.succ stop)) D.T:=(succ_le_lt A C _ _).mp hPaid
  have step(z:A.α)(prev:feval E (Arithmetic.push z η) rewindD3476):feval E (Arithmetic.push (A.succ z) η) rewindD3476:=by
    apply (exactD _).mpr;intro p hp
    have hsum:A.add (A.succ p) z=stop:=by rw [succ_add A C,←(C).addS];exact hp
    have hz:leP A z stop:=hsum ▸ add_ge_right A C _ _
    have ht:ltP A (A.add start z) D.T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ _ ((lt_succ_le A C _ _).mpr hz)) hend
    obtain ⟨hfr,ho⟩:=frozenToFrame3468 A P Q B D.n D.T start (A.add start z) st D.ip st D.ip (A.succ p) D.h D.k D.W _ WD.V hf.1 (((exactD _).mp prev _ hsum).1)
    let D':ScanData3484 A P:={D with base:=start}
    let WD':WriteData3500 A P:={WD with D:=D'}
    have hcur:wf3500 A P WD' (A.add start z) 25 r (A.succ p):=⟨hfr,ho,((exactD _).mp prev _ hsum).2⟩
    have hple:leP A (A.succ p) stop:=hsum ▸ add_ge_left A _ _
    have hn:wf3500 A P WD' (sc M (A.add start z)) 25 r p:=by
      rcases hBinary (A.succ p) (succ_pos A C _) hple with h0|h1
      · exact writeRewindData3500 A P WD' _ _ _ r 0 hr (by decide) ht rfl hcur h0
      · exact writeRewindData3500 A P WD' _ _ _ r 1 hr (by decide) ht rfl hcur h1
    have htime:sc M (A.add start z)=A.add start (A.succ z):=by rw [scEq3005 A P,(C).addS]
    rw [htime] at hn
    exact ⟨frameToFrozen3468 A P Q B D.n D.T start _ st D.ip st D.ip p D.h D.k D.W _ WD.V hf.1 hn.1 hn.2.1,hn.2.2⟩
  obtain ⟨hp,hbits⟩:=((exactD _).mp (expanded_induction A C rewindD3476 η hb step stop) A.zero (zero_add A C _))
  obtain ⟨hfr,ho⟩:=frozenToFrame3468 A P Q B D.n D.T start (A.add start stop) st D.ip st D.ip A.zero D.h D.k D.W _ WD.V hf.1 hp
  have hcur:wf3500 A P WD (A.add start stop) 25 r A.zero:=⟨hfr,ho,fun j hj=>(hf.2.2 j hj).trans (hbits j hj)⟩
  have ht:ltP A (A.add start stop) D.T:=lt_trans A C _ _ _ (add_lt_mono_left A C _ _ _ (lt_self_succ A C stop)) hend
  have hn:=writeRewindExit3500 A P WD _ r hr ht hcur hLeft
  rw [scEq3005 A P,←(C).addS] at hn
  have hfinal:=afterWrite3500 A P WD _ r hr hend hn hLeft
  rw [scEq3005 A P] at hfinal
  exact hfinal

#print axioms writeRewindData3500
#print axioms writeRewindExit3500
#print axioms afterWrite3500
#print axioms actualWriteRewind3500
end ATG.PAResearch.D3500
