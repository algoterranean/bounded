import WriteSkip3500
import ColumnSeek3484
namespace ATG.PAResearch.D3500
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549 ATG.PAResearch.L2781
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.L3229
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3380 ATG.PAResearch.A3377 ATG.PAResearch.A3385
open ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452 ATG.PAResearch.D3460 ATG.PAResearch.D3468
open ATG.PAResearch.D3484 ATG.PAResearch.D3492
open ATG.TwoSorted
open Arithmetic (feval teval)
open scoped Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)(WD:WriteData3500 A P)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C

-- Every real marker miss advances exactly 16 physical steps and 15
-- tape positions. Internal PA induction over arbitrary source columns
-- of the actual physical grid, not external standard Nat recursion.
include P in
theorem actualWriteColumnSeek3500(start goal:A.α)(r:Nat)(hr:r<5)
    (hPaid:leP A (A.add start (A.mul (num M 16) goal)) WD.D.T)
    (hLegal:∀x,leP A x WD.D.T→∃w:Nat,w<3∧WD.V (num M 0) x=num M w)
    (hf:wf3500 A P WD start 16 r (gridPos3452 A P A.zero r 2))
    (hMiss:∀z,ltP A z goal→WD.V (num M 0) (gridPos3452 A P z r 2)=A.zero):
    ∀z,leP A z goal→wf3500 A P WD (A.add start (A.mul (num M 16) z)) 16 r
      (gridPos3452 A P z r 2):=by
  let Q:=scanQ3484 A P WD.D
  let B:=scanB3484 A P WD.D
  let st:=coreOrdinal3468 A P WD.D.q WD.rid WD.D.side.val 16 r
  let tr:=r
  let η:=seekEnv3484 A Q B WD.D.n WD.D.T start start st WD.D.ip WD.D.h WD.D.k WD.D.W goal (num M (3*tr+2)) WD.D.base
  have exactD(z:A.α):feval E (Arithmetic.push z η) seekD3484↔
      (leP A z goal→FrozenFrame3460 A P Q B WD.D.n WD.D.T start (A.add start (A.mul (num M 16) z)) st WD.D.ip (gridPos3452 A P z tr 2) WD.D.h WD.D.k WD.D.W∧
        ∀j,ltP A j WD.D.k→((M).bit (sOutBit M Q B WD.D.n WD.D.T WD.D.base j) WD.D.W↔
          (M).bit (sOutBit M Q B WD.D.n WD.D.T (A.add start (A.mul (num M 16) z)) j) WD.D.W)):=seekExact3484 A P z Q B WD.D.n WD.D.T start start st WD.D.ip WD.D.h WD.D.k WD.D.W goal WD.D.base tr
  have hb:feval E (Arithmetic.push A.zero η) seekD3484:=by
    apply (exactD _).mpr;intro _
    rw [(C).mul0,(C).add0]
    exact ⟨frameToFrozen3468 A P Q B WD.D.n WD.D.T start start st WD.D.ip st WD.D.ip _ WD.D.h WD.D.k WD.D.W _ WD.V hf.1 hf.1 hf.2.1,hf.2.2⟩
  have step(z:A.α)(prev:feval E (Arithmetic.push z η) seekD3484):feval E (Arithmetic.push (A.succ z) η) seekD3484:=by
    apply (exactD _).mpr;intro hz
    have hz':ltP A z goal:=(succ_le_lt A C _ _).mp hz
    obtain ⟨hp,hbits⟩:=((exactD _).mp prev (lt_le A _ _ hz'))
    obtain ⟨hfr,ho⟩:=frozenToFrame3468 A P Q B WD.D.n WD.D.T start (A.add start (A.mul (num M 16) z)) st WD.D.ip st WD.D.ip _ WD.D.h WD.D.k WD.D.W _ WD.V hf.1 hp
    have hcur:wf3500 A P WD (A.add start (A.mul (num M 16) z)) 16 r (gridPos3452 A P z tr 2):=⟨hfr,ho,hbits⟩
    have hbound:leP A (A.add (A.add start (A.mul (num M 16) z)) (num M 16)) WD.D.T:=by
      rw [add_assoc A C,←(C).mulS]
      exact le_trans A C _ _ _ (add_mono_left A C _ _ _ (mul_mono_left A C _ _ _ hz)) hPaid
    have hn:=writeMissSkip3500 A P WD _ _ r hr hbound hLegal hcur (hMiss z hz')
    rw [add_assoc A C,←(C).mulS,←gridPosSuccessor3452 A P] at hn
    exact ⟨frameToFrozen3468 A P Q B WD.D.n WD.D.T start _ st WD.D.ip st WD.D.ip _ WD.D.h WD.D.k WD.D.W _ WD.V hf.1 hn.1 hn.2.1,hn.2.2⟩
  intro z hz
  obtain ⟨hp,hbits⟩:=((exactD _).mp (expanded_induction A C seekD3484 η hb step z) hz)
  obtain ⟨hfr,ho⟩:=frozenToFrame3468 A P Q B WD.D.n WD.D.T start _ st WD.D.ip st WD.D.ip _ WD.D.h WD.D.k WD.D.W _ WD.V hf.1 hp
  exact ⟨hfr,ho,hbits⟩
#print axioms actualWriteColumnSeek3500
end ATG.PAResearch.D3500
