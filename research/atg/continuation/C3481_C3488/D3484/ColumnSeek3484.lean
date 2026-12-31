import SkipRun3484
import RightSweep3468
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
local notation "H" => expanded_base A C

-- z q b n T old start state ip h k W goal off baseline
def seekMap3484:TS:=fun j=>match j with
 | 0=>.var 1 | 1=>.var 2 | 2=>.var 3 | 3=>.var 4 | 4=>.var 5
 | 5=>.add (.var 6) (.mul (coeffT3356 16) (.var 0)) | 6=>.var 7 | 7=>.var 8
 | 8=>.add (.succ (.mul (coeffT3356 15) (.var 0))) (.var 13)
 | 9=>.var 9 | 10=>.var 10 | _=>.var 11
def seekOut3484:DFormula:=
  .all (.imp (dlt (.var 0) (.var 11))
    (bitEqD3460 (.var 12)
      (outBitT3468 (.var 2) (.var 3) (.var 4) (.var 5) (.var 15) (.var 0))
      (outBitT3468 (.var 2) (.var 3) (.var 4) (.var 5) (.add (.var 7) (.mul (coeffT3356 16) (.var 1))) (.var 0))))
def seekD3484:DFormula:=.imp (dle (.var 0) (.var 12)) (dand (substF seekMap3484 frozenFrameD3460) seekOut3484)
def seekEnv3484(q b n T old start s ip h k W goal off baseline:A.α):A.Env
 | 0 => q
 | 1 => b
 | 2 => n
 | 3 => T
 | 4 => old
 | 5 => start
 | 6 => s
 | 7 => ip
 | 8 => h
 | 9 => k
 | 10 => W
 | 11 => goal
 | 12 => off
 | _ => baseline

include P in
theorem seekExact3484(z q b n T old start s ip h k W goal baseline:A.α)(track:Nat):
    feval E (Arithmetic.push z (seekEnv3484 A q b n T old start s ip h k W goal (num M (3*track+2)) baseline)) seekD3484↔
    (leP A z goal→FrozenFrame3460 A P q b n T old (A.add start (A.mul (num M 16) z)) s ip (gridPos3452 A P z track 2) h k W∧
      ∀j,ltP A j k→((M).bit (sOutBit M q b n T baseline j) W↔(M).bit (sOutBit M q b n T (A.add start (A.mul (num M 16) z)) j) W)):=by
  unfold seekD3484
  change (feval E _ (dle _ _)→feval E _ (dand _ _))↔_
  rw [Arithmetic.dle_eval E H,Arithmetic.dand_eval,Arithmetic.substF_eval,frozenFrameExact3460 A P]
  simp only [Arithmetic.envT,seekMap3484,Arithmetic.teval,coeffTExact3356 A P,gridPos3452]
  apply imp_congr Iff.rfl
  apply and_congr Iff.rfl
  unfold seekOut3484
  change (∀j,feval E (Arithmetic.push j _) (dlt _ _)→feval E _ (bitEqD3460 _ _ _))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H,bitEqExact3460 A P,outBitTExact3468 A P,outBitTExact3468 A P]
  simp only [Arithmetic.teval,coeffTExact3356 A P] <;> rfl

-- Every real marker miss advances exactly 16 physical steps and 15
-- tape positions. Internal PA induction over arbitrary source columns
-- of the actual physical grid, not external standard Nat recursion.
include P in
theorem actualColumnSeek3484(start goal:A.α)(r:Nat)(hr:r<121)
    (hPaid:leP A (A.add start (A.mul (num M 16) goal)) D.T)
    (hLegal:∀x,leP A x D.T→∃w:Nat,w<3∧D.V (num M 0) x=num M w)
    (hf:scanFrame3484 A P D start 10 r (gridPos3452 A P A.zero (readSlot3364 r).1 2))
    (hMiss:∀z,ltP A z goal→D.V (num M 0) (gridPos3452 A P z (readSlot3364 r).1 2)=A.zero):
    ∀z,leP A z goal→scanFrame3484 A P D (A.add start (A.mul (num M 16) z)) 10 r
      (gridPos3452 A P z (readSlot3364 r).1 2):=by
  let Q:=scanQ3484 A P D
  let B:=scanB3484 A P D
  let st:=coreOrdinal3468 A P D.q D.s D.side.val 10 r
  let tr:=(readSlot3364 r).1
  let η:=seekEnv3484 A Q B D.n D.T start start st D.ip D.h D.k D.W goal (num M (3*tr+2)) D.base
  have exactD(z:A.α):feval E (Arithmetic.push z η) seekD3484↔
      (leP A z goal→FrozenFrame3460 A P Q B D.n D.T start (A.add start (A.mul (num M 16) z)) st D.ip (gridPos3452 A P z tr 2) D.h D.k D.W∧
        ∀j,ltP A j D.k→((M).bit (sOutBit M Q B D.n D.T D.base j) D.W↔
          (M).bit (sOutBit M Q B D.n D.T (A.add start (A.mul (num M 16) z)) j) D.W)):=seekExact3484 A P z Q B D.n D.T start start st D.ip D.h D.k D.W goal D.base tr
  have hb:feval E (Arithmetic.push A.zero η) seekD3484:=by
    apply (exactD _).mpr;intro _
    rw [(C).mul0,(C).add0]
    exact ⟨frameToFrozen3468 A P Q B D.n D.T start start st D.ip st D.ip _ D.h D.k D.W _ D.V hf.1 hf.1 hf.2.1,hf.2.2⟩
  have step(z:A.α)(prev:feval E (Arithmetic.push z η) seekD3484):feval E (Arithmetic.push (A.succ z) η) seekD3484:=by
    apply (exactD _).mpr;intro hz
    have hz':ltP A z goal:=(succ_le_lt A C _ _).mp hz
    obtain ⟨hp,hbits⟩:=((exactD _).mp prev (lt_le A _ _ hz'))
    obtain ⟨hfr,ho⟩:=frozenToFrame3468 A P Q B D.n D.T start (A.add start (A.mul (num M 16) z)) st D.ip st D.ip _ D.h D.k D.W _ D.V hf.1 hp
    have hcur:scanFrame3484 A P D (A.add start (A.mul (num M 16) z)) 10 r (gridPos3452 A P z tr 2):=⟨hfr,ho,hbits⟩
    have hbound:leP A (A.add (A.add start (A.mul (num M 16) z)) (num M 16)) D.T:=by
      rw [add_assoc A C,←(C).mulS]
      exact le_trans A C _ _ _ (add_mono_left A C _ _ _ (mul_mono_left A C _ _ _ hz)) hPaid
    have hn:=missAndSkip3484 A P D _ _ r hr hbound hLegal hcur (hMiss z hz')
    rw [add_assoc A C,←(C).mulS,←gridPosSuccessor3452 A P] at hn
    exact ⟨frameToFrozen3468 A P Q B D.n D.T start _ st D.ip st D.ip _ D.h D.k D.W _ D.V hf.1 hn.1 hn.2.1,hn.2.2⟩
  intro z hz
  obtain ⟨hp,hbits⟩:=((exactD _).mp (expanded_induction A C seekD3484 η hb step z) hz)
  obtain ⟨hfr,ho⟩:=frozenToFrame3468 A P Q B D.n D.T start _ st D.ip st D.ip _ D.h D.k D.W _ D.V hf.1 hp
  exact ⟨hfr,ho,hbits⟩
#print axioms seekExact3484
#print axioms actualColumnSeek3484
end ATG.PAResearch.D3484
