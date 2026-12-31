import SearchStepUnique3411
import PrefixInduct3253
namespace ATG.PAResearch.Z3411
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3253
open ATG.PAResearch.Z3379 ATG.PAResearch.ROOT3399 ATG.PAResearch.D3404
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
set_option maxHeartbeats 7000000
set_option maxRecDepth 15000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "X" => expanded A C
local notation "H" => expanded_base A C

-- Same horizon. Actual two string words are V (index0) and W (index1).
def searchEqFormula3411:Formula:=
  let i:=free 4
  let same:=fun a:PaperI.NativeFormula.E=>iff (bit a 0) (bit a 1)
  (PaperI.NativeFormula.and (all (succ dynQ) fun s=>same (dynState .search i s))
    (PaperI.NativeFormula.and (all (succ dynN) fun s=>same (dynIn .search i s))
      (PaperI.NativeFormula.and (all (numeral 2) fun j=>imp (lt j (numeral 2)) (all dynT fun p=>
        PaperI.NativeFormula.and (same (dynHead .search i j p))
          (PaperI.NativeFormula.and (same (dynCell .search i j p)) (same (succ (dynCell .search i j p))))))
        (PaperI.NativeFormula.and (all dynT fun j=>same (dynOutLen .search i j))
          (all dynT fun j=>same (dynOutBit .search i j)))))) 0

def searchEqNum3411:TS
  | 0=>.var 1 | 1=>.var 2 | 2=>.var 3 | 3=>.var 4 | _=>.var 0
def searchEqStr3411:TS
  | 0=>.var 5 | _=>.var 6
def searchEqD3411:DFormula:=trueChecker3157 searchEqFormula3411 searchEqNum3411 searchEqStr3411
def searchEqEnv3411(i q b n T V W:A.α):A.Env
  | 0=>i | 1=>q | 2=>b | 3=>n | 4=>T | 5=>V | _=>W

include P in
theorem searchEqExact3411(q b n T i W V:A.α):
    feval X (searchEqEnv3411 A i q b n T V W) searchEqD3411↔SearchSame3404 A P q b n T i i W V:=by
  unfold searchEqD3411
  rw [trueCheckerExact3157 A P]
  change ((∀s,leP A s (sc M q)→(_→_)∧(_→_))∧
    (∀s,leP A s (sc M n)→(_→_)∧(_→_))∧
    (∀j,leP A j (num M 2)→ltI M j (num M 2)→∀p,leP A p T→
      (((M).bit (sHeadAt M q b n T i j p) V→(M).bit (sHeadAt M q b n T i j p) W)∧
       ((M).bit (sHeadAt M q b n T i j p) W→(M).bit (sHeadAt M q b n T i j p) V))∧_)∧_∧_)↔_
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

def searchBoundEqD3411:DFormula:=.imp (dle (.var 0) (.var 4)) searchEqD3411

include P in
theorem searchBoundEqExact3411(q b n T i W V:A.α):
    feval X (searchEqEnv3411 A i q b n T V W) searchBoundEqD3411↔
      (leP A i T→SearchSame3404 A P q b n T i i W V):=by
  unfold searchBoundEqD3411
  change (feval X _ (dle _ _)→feval X _ searchEqD3411)↔_
  rw [Arithmetic.dle_eval X H,searchEqExact3411 A P]
  rfl

#print axioms searchEqExact3411
#print axioms searchBoundEqExact3411
end ATG.PAResearch.Z3411
