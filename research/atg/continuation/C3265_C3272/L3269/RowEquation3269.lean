import RowEqual3269
import PrefixInduct3253
namespace ATG.PAResearch.L3269
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253 ATG.PAResearch.L3261
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 7000000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C
-- Same original layout, with the horizon explicitly selected from parameter T or Z.
def rowBase3269(t i:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=
  add dynRankSize (mul i (add (add (add dynHeadBase (mul (numeral 5) (succ t))) (mul (numeral 10) (succ t))) zero))
def rowState3269(t i s:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=add (rowBase3269 t i) s
def rowInput3269(t i s:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=add (rowBase3269 t i) (add (add dynQ (numeral 2)) s)
def rowHead3269(t i j p:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=add (rowBase3269 t i) (add dynHeadBase (add (mul j (succ t)) p))
def rowCell3269(t i j p:PaperI.NativeFormula.E):PaperI.NativeFormula.E:=add (rowBase3269 t i)
  (add (add dynHeadBase (mul (numeral 5) (succ t))) (mul (numeral 2) (add (mul j (succ t)) p)))
def rowEqFormula3269:Formula:=
  let z:=free 5;let i:=free 4
  (PaperI.NativeFormula.and (all (succ dynQ) fun s=>iff (bit (rowState3269 dynT i s) 0) (bit (rowState3269 z i s) 1))
    (PaperI.NativeFormula.and (all (succ dynN) fun s=>iff (bit (rowInput3269 dynT i s) 0) (bit (rowInput3269 z i s) 1))
      (all (numeral 5) fun j=>imp (lt j (numeral 5)) (all z fun p=>
        PaperI.NativeFormula.and (iff (bit (rowHead3269 dynT i j p) 0) (bit (rowHead3269 z i j p) 1))
          (PaperI.NativeFormula.and (iff (bit (rowCell3269 dynT i j p) 0) (bit (rowCell3269 z i j p) 1))
            (iff (bit (succ (rowCell3269 dynT i j p)) 0) (bit (succ (rowCell3269 z i j p)) 1))))))) 0
def eqNumMap3269:TS
  | 0=>.var 1 | 1=>.var 2 | 2=>.var 3 | 3=>.var 4 | 4=>.var 0 | _=>.var 5
def eqStrMap3269:TS
  | 0=>.var 6 | _=>.var 7
def rowEqD3269:DFormula:=trueChecker3157 rowEqFormula3269 eqNumMap3269 eqStrMap3269
def eqEnv3269(i q b n T Z W V:A.α):A.Env
  | 0=>i | 1=>q | 2=>b | 3=>n | 4=>T | 5=>Z | 6=>W | _=>V
include P in
theorem rowEqExact3269(q b n T Z i W V:A.α):
    feval X (eqEnv3269 A i q b n T Z W V) rowEqD3269↔RowEqual3269 A P q b n T Z i W V:=by
  unfold rowEqD3269
  rw [trueCheckerExact3157 A P]
  change (_∧_∧_)↔_
  have he:∀j,ltI M j (num M 5)↔ltP A j (num M 5):=fun j=>strictPA3085 A P _ _
  change ((∀s,leP A s (sc M q)→(_→_)∧(_→_))∧
    (∀s,leP A s (sc M n)→(_→_)∧(_→_))∧
    (∀j,leP A j (num M 5)→ltI M j (num M 5)→∀p,leP A p Z→
      (((M).bit (headAtI M q b n T i j p) W→(M).bit (headAtI M q b n Z i j p) V)∧
       ((M).bit (headAtI M q b n Z i j p) V→(M).bit (headAtI M q b n T i j p) W))∧_))↔_
  constructor
  · rintro ⟨hs,hin,hw⟩
    exact ⟨fun s hs'=>⟨(hs s hs').1,(hs s hs').2⟩,fun s hs'=>⟨(hin s hs').1,(hin s hs').2⟩,
      fun j p hj hp=>⟨(hw j (lt_le A _ _ hj) ((he j).mpr hj) p hp).1.1,(hw j (lt_le A _ _ hj) ((he j).mpr hj) p hp).1.2⟩,
      fun j p hj hp=>by
        obtain ⟨_,⟨a,b⟩,⟨c,d⟩⟩:=hw j (lt_le A _ _ hj) ((he j).mpr hj) p hp
        exact ⟨⟨a,b⟩,⟨c,d⟩⟩⟩
  · intro h
    refine ⟨fun s hs=>⟨(h.state s hs).mp,(h.state s hs).mpr⟩,
      fun s hs=>⟨(h.input s hs).mp,(h.input s hs).mpr⟩,?_⟩
    intro j _ hj p hp
    have hJ:=(he j).mp hj
    obtain ⟨a,b⟩:=h.cell j p hJ hp
    exact ⟨⟨(h.head j p hJ hp).mp,(h.head j p hJ hp).mpr⟩,⟨a.mp,a.mpr⟩,⟨b.mp,b.mpr⟩⟩
#print axioms rowEqExact3269
end ATG.PAResearch.L3269
