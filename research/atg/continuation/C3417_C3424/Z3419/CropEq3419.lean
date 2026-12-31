import CropStepUnique3419
import PrefixInduct3253
namespace ATG.PAResearch.Z3419
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404 ATG.PAResearch.Z3411
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 7000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C
local notation "H" => expanded_base A C

-- Actual search layout, with arbitrary horizon term t (T or Z).
def cropCellBase3419(t:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=
  add dynHeadBase (mul (numeral 2) (succ t))
def cropOutBase3419(t:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=
  add (cropCellBase3419 t) (mul (numeral 4) (succ t))
def cropBase3419(t i:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=
  add dynRankSize (mul i (add (cropOutBase3419 t) (mul (numeral 2) (succ t))))
def cropState3419(t i j:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=add (cropBase3419 t i) j
def cropInput3419(t i j:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=add (cropBase3419 t i) (add (add dynQ (numeral 2)) j)
def cropHead3419(t i j p:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=
  add (cropBase3419 t i) (add dynHeadBase (add (mul j (succ t)) p))
def cropCell3419(t i j p:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=
  add (cropBase3419 t i) (add (cropCellBase3419 t) (mul (numeral 2) (add (mul j (succ t)) p)))
def cropLen3419(t i j:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=
  add (cropBase3419 t i) (add (cropOutBase3419 t) j)
def cropBit3419(t i j:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=
  add (cropBase3419 t i) (add (cropOutBase3419 t) (add (succ t) j))

def cropEqFormula3419:Formula:=
  let i:=free 4;let z:=free 5
  let same:=fun a b:PaperI.NativeFormula.E=>iff (bit a 0) (bit b 1)
  (PaperI.NativeFormula.and (all (succ dynQ) fun s=>same (cropState3419 z i s) (cropState3419 dynT i s))
    (PaperI.NativeFormula.and (all (succ dynN) fun s=>same (cropInput3419 z i s) (cropInput3419 dynT i s))
      (PaperI.NativeFormula.and (all (numeral 2) fun j=>imp (lt j (numeral 2)) (all z fun p=>
        PaperI.NativeFormula.and (same (cropHead3419 z i j p) (cropHead3419 dynT i j p))
          (PaperI.NativeFormula.and (same (cropCell3419 z i j p) (cropCell3419 dynT i j p))
            (same (succ (cropCell3419 z i j p)) (succ (cropCell3419 dynT i j p))))))
        (PaperI.NativeFormula.and (all z fun j=>same (cropLen3419 z i j) (cropLen3419 dynT i j))
          (all z fun j=>same (cropBit3419 z i j) (cropBit3419 dynT i j)))))) 0

def cropEqNum3419:TS
  | 0=>.var 1 | 1=>.var 2 | 2=>.var 3 | 3=>.var 4 | 4=>.var 0 | _=>.var 5
def cropEqStr3419:TS
  | 0=>.var 6 | _=>.var 7
def cropEqD3419:DFormula:=trueChecker3157 cropEqFormula3419 cropEqNum3419 cropEqStr3419
def cropEqEnv3419(i q b n T Z V W:A.α):A.Env
  | 0=>i | 1=>q | 2=>b | 3=>n | 4=>T | 5=>Z | 6=>V | _=>W

include P in
theorem cropEqExact3419(q b n T Z i W V:A.α):
    feval X (cropEqEnv3419 A i q b n T Z V W) cropEqD3419↔SearchCropSame3419 A P q b n T Z i W V:=by
  unfold cropEqD3419
  rw [trueCheckerExact3157 A P]
  change ((∀s,leP A s (sc M q)→(_→_)∧(_→_))∧
    (∀s,leP A s (sc M n)→(_→_)∧(_→_))∧
    (∀j,leP A j (num M 2)→ltI M j (num M 2)→∀p,leP A p Z→
      (((M).bit (sHeadAt M q b n Z i j p) V→(M).bit (sHeadAt M q b n T i j p) W)∧
       ((M).bit (sHeadAt M q b n T i j p) W→(M).bit (sHeadAt M q b n Z i j p) V))∧_)∧_∧_)↔_
  constructor
  · rintro ⟨hs,hin,hw,hl,ho⟩
    exact ⟨fun s hs'=>⟨(hs s hs').1,(hs s hs').2⟩,fun s hs'=>⟨(hin s hs').1,(hin s hs').2⟩,
      fun j p hj hp=>⟨(hw j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj) p hp).1.1,
        (hw j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj) p hp).1.2⟩,
      fun j p hj hp=>by
        obtain ⟨_,⟨a,b⟩,⟨c,d⟩⟩:=hw j (lt_le A _ _ hj) ((strictPA3085 A P _ _).mpr hj) p hp
        exact ⟨⟨a,b⟩,⟨c,d⟩⟩,
      fun j hj=>⟨(hl j hj).1,(hl j hj).2⟩,fun j hj=>⟨(ho j hj).1,(ho j hj).2⟩⟩
  · intro h
    refine ⟨fun s hs=>⟨(h.state s hs).mp,(h.state s hs).mpr⟩,
      fun s hs=>⟨(h.input s hs).mp,(h.input s hs).mpr⟩,?_ ,
      fun j hj=>⟨(h.len j hj).mp,(h.len j hj).mpr⟩,fun j hj=>⟨(h.out j hj).mp,(h.out j hj).mpr⟩⟩
    intro j _ hj p hp
    have hJ:=(strictPA3085 A P _ _).mp hj
    obtain ⟨a,b⟩:=h.cell j p hJ hp
    exact ⟨⟨(h.head j p hJ hp).mp,(h.head j p hJ hp).mpr⟩,⟨a.mp,a.mpr⟩,⟨b.mp,b.mpr⟩⟩

def cropBoundEqD3419:DFormula:=.imp (dle (.var 0) (.var 5)) cropEqD3419

include P in
theorem cropBoundEqExact3419(q b n T Z i W V:A.α):
    feval X (cropEqEnv3419 A i q b n T Z V W) cropBoundEqD3419↔
      (leP A i Z→SearchCropSame3419 A P q b n T Z i W V):=by
  unfold cropBoundEqD3419
  change (feval X _ (dle _ _)→feval X _ cropEqD3419)↔_
  rw [Arithmetic.dle_eval X H,cropEqExact3419 A P]
  rfl

#print axioms cropEqExact3419
#print axioms cropBoundEqExact3419
end ATG.PAResearch.Z3419
