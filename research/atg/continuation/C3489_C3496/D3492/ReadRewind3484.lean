import ReadRows3484
import RewindSweep3476
namespace ATG.PAResearch.D3484
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468
open ATG.TwoSorted
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)(D:ScanData3484 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

def rewindPhase3484(last:Bool):Fin 27:=if last then 8 else 7
def rewindExit3484(last:Bool):Fin 27:=if last then 5 else 4

include P in
theorem readRewindData3484(i p p':A.α)(last:Bool)(r w:Nat)(hr:r<(if last then 243 else 121))(hw:w<2)
    (ht:ltP A i D.T)(hp:A.succ p'=p)
    (hf:scanFrame3484 A P D i (rewindPhase3484 last) r p)
    (hW:D.V (num M 0) p=num M w):
    scanFrame3484 A P D (sc M i) (rewindPhase3484 last) r p':=by
  cases last <;> simp only [rewindPhase3484,if_true,if_false, Bool.false_eq_true] at *
  all_goals
    first | apply scanAdvance3484 A P D i p p' 7 7 r r w 0 ht | apply scanAdvance3484 A P D i p p' 8 8 r r w 0 ht
    · exact ⟨hr,D.hs⟩
    · exact ⟨hr,D.hs⟩
    · decide
    · omega
    · simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364,show w≠2 by omega]
    · exact Or.inl ⟨rfl,hp⟩
    · exact hf
    · exact hW

include P in
theorem readRewindExit3484(i:A.α)(last:Bool)(r:Nat)(hr:r<(if last then 243 else 121))
    (ht:ltP A i D.T)
    (hf:scanFrame3484 A P D i (rewindPhase3484 last) r A.zero)
    (hW:D.V (num M 0) A.zero=num M 2):
    scanFrame3484 A P D (sc M i) (rewindExit3484 last) r A.zero:=by
  cases last <;> simp only [rewindPhase3484,rewindExit3484,if_true,if_false,Bool.false_eq_true] at *
  all_goals
    first | apply scanAdvance3484 A P D i A.zero A.zero 7 4 r r 2 1 ht | apply scanAdvance3484 A P D i A.zero A.zero 8 5 r r 2 1 ht
    · exact ⟨hr,D.hs⟩
    · exact ⟨hr,D.hs⟩
    · decide
    · decide
    · simp [oldDispatch3364,D.hg,Id.run,pure,Bind.bind,slotRad3364]
    · exact Or.inr (Or.inl ⟨rfl,rfl⟩)
    · exact hf
    · exact hW

-- Generic actual arbitrary-internal rewind with saved finite
-- read accumulator. The literal rewind formula from C3476 is used
-- unchanged, with actual phase/slot ordinal as the packed state.
include P in
theorem actualReadRewind3484(start stop:A.α)(last:Bool)(r:Nat)(hr:r<(if last then 243 else 121))
    (hPaid:leP A (A.add start (A.succ stop)) D.T)
    (hf:scanFrame3484 A P D start (rewindPhase3484 last) r stop)
    (hBinary:∀p,ltP A A.zero p→leP A p stop→D.V (num M 0) p=A.zero∨D.V (num M 0) p=num M 1)
    (hLeft:D.V (num M 0) A.zero=num M 2):
    scanFrame3484 A P D (A.add start (A.succ stop)) (rewindExit3484 last) r A.zero:=by
  let Q:=scanQ3484 A P D
  let B:=scanB3484 A P D
  let st:=coreOrdinal3468 A P D.q D.s D.side.val (rewindPhase3484 last).val r
  let η:=rightEnv3468 A Q B D.n D.T start start st D.ip D.h D.k D.W stop
  have exactD(z:A.α):feval E (Arithmetic.push z η) rewindD3476↔
      (∀p,A.add p z=stop→FrozenFrame3460 A P Q B D.n D.T start (A.add start z) st D.ip p D.h D.k D.W∧
        ∀j,ltP A j D.k→((M).bit (sOutBit M Q B D.n D.T start j) D.W↔(M).bit (sOutBit M Q B D.n D.T (A.add start z) j) D.W)):=rewindExact3476 A P z Q B D.n D.T start start st D.ip D.h D.k D.W stop
  have hb:feval E (Arithmetic.push A.zero η) rewindD3476:=by
    apply (exactD _).mpr;intro p hp
    rw [(C).add0] at hp
    subst p
    rw [(C).add0]
    exact ⟨frameToFrozen3468 A P Q B D.n D.T start start st D.ip st D.ip stop D.h D.k D.W _ D.V hf.1 hf.1 hf.2.1,fun _ _=>Iff.rfl⟩
  have step(z:A.α)(prev:feval E (Arithmetic.push z η) rewindD3476):feval E (Arithmetic.push (A.succ z) η) rewindD3476:=by
    apply (exactD _).mpr;intro p hp
    have hsum:A.add (A.succ p) z=stop:=by rw [succ_add A C,←(C).addS];exact hp
    have hz:leP A z stop:=hsum ▸ add_ge_right A C _ _
    have ht:ltP A (A.add start z) D.T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ ((lt_succ_le A C _ _).mpr hz)) hPaid
    obtain ⟨hfr,ho⟩:=frozenToFrame3468 A P Q B D.n D.T start (A.add start z) st D.ip st D.ip (A.succ p) D.h D.k D.W _ D.V hf.1 (((exactD _).mp prev _ hsum).1)
    -- The induction output relation starts at actual start, while the
    -- scan context may start earlier. Replace only the reference row.
    let D' : ScanData3484 A P:={D with base:=start}
    have hcur:scanFrame3484 A P D' (A.add start z) (rewindPhase3484 last) r (A.succ p):=⟨hfr,ho,((exactD _).mp prev _ hsum).2⟩
    have hple:leP A (A.succ p) stop:=hsum ▸ add_ge_left A _ _
    have hn:scanFrame3484 A P D' (sc M (A.add start z)) (rewindPhase3484 last) r p:=by
      rcases hBinary (A.succ p) (succ_pos A C _) hple with h0|h1
      · exact readRewindData3484 A P D' _ _ _ last r 0 hr (by decide) ht rfl hcur h0
      · exact readRewindData3484 A P D' _ _ _ last r 1 hr (by decide) ht rfl hcur h1
    have htime:sc M (A.add start z)=A.add start (A.succ z):=by rw [scEq3005 A P,(C).addS]
    rw [htime] at hn
    exact ⟨frameToFrozen3468 A P Q B D.n D.T start _ st D.ip st D.ip p D.h D.k D.W _ D.V hf.1 hn.1 hn.2.1,hn.2.2⟩
  obtain ⟨hp,hbits⟩:=((exactD _).mp (expanded_induction A C rewindD3476 η hb step stop) A.zero (zero_add A C _))
  obtain ⟨hfr,ho⟩:=frozenToFrame3468 A P Q B D.n D.T start (A.add start stop) st D.ip st D.ip A.zero D.h D.k D.W _ D.V hf.1 hp
  have hcur:scanFrame3484 A P D (A.add start stop) (rewindPhase3484 last) r A.zero:=⟨hfr,ho,fun j hj=>(hf.2.2 j hj).trans (hbits j hj)⟩
  have ht:ltP A (A.add start stop) D.T:=lt_le_trans A C _ _ _ (add_lt_mono_left A C _ _ _ (lt_self_succ A C stop)) hPaid
  have hn:=readRewindExit3484 A P D _ last r hr ht hcur hLeft
  rw [scEq3005 A P,←(C).addS] at hn
  exact hn
#print axioms readRewindData3484
#print axioms readRewindExit3484
#print axioms actualReadRewind3484
end ATG.PAResearch.D3484
