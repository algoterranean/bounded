import MaxRun3423
import FrameSyntax3409
import WholeToken3409
namespace ATG.PAResearch.ROOT3423
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.A3401 ATG.PAResearch.A3409 ATG.PAResearch.D3356 ATG.PAResearch.L3269
open Arithmetic (feval teval)
set_option maxHeartbeats 8000000
set_option maxRecDepth 20000
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C
local notation "H" => expanded_base A C
local notation "Q" => expanded_half A C

-- Exact raw three-bit token at zero-based token index j: 100.
def RawStroke3423(F j:A.α):Prop:=
  let p:=A.mul j (num M 3)
  (M).bit p F∧¬(M).bit (A.succ p) F∧¬(M).bit (A.succ (A.succ p)) F
def strokeD3423(F j:PATerm):DFormula:=
  let p:=.mul j (coeffT3356 3)
  dand (bitD F p) (dand (.neg (bitD F (.succ p))) (.neg (bitD F (.succ (.succ p)))))
def blockD3423(F s len:PATerm):DFormula:=
  .all (.imp (dlt (.var 0) (liftT len)) (strokeD3423 (liftT F) (.add (liftT s) (.var 0))))
def endingD3423(F k run:PATerm):DFormula:=
  dand (.ex (dand (.eq (.add (.var 0) (liftT run)) (liftT k))
          (blockD3423 (liftT F) (.var 0) (liftT run))))
    (.all (.all (.imp (dand (.eq (.add (.var 1) (.var 0)) (liftT (liftT k)))
         (blockD3423 (liftT (liftT F)) (.var 1) (.var 0))) (dle (.var 0) (liftT (liftT run))))))
def maximalD3423(F k mx:PATerm):DFormula:=
  dand (.ex (dand (dle (.add (.var 0) (liftT mx)) (liftT k))
          (blockD3423 (liftT F) (.var 0) (liftT mx))))
    (.all (.all (.imp (dand (dle (.add (.var 1) (.var 0)) (liftT (liftT k)))
         (blockD3423 (liftT (liftT F)) (.var 1) (.var 0))) (dle (.var 0) (liftT (liftT mx))))))

include P in
theorem strokeExact3423(ρ:A.Env)(F j:PATerm):
    feval E ρ (strokeD3423 F j)↔RawStroke3423 A P (teval E ρ F) (teval E ρ j):=by
  simp only [strokeD3423,Arithmetic.dand_eval,Arithmetic.feval,bitD_internal E H Q,Arithmetic.teval,coeffTExact3356 A P,RawStroke3423]
  rfl
include P in
theorem blockExact3423(ρ:A.Env)(F s len:PATerm):
    feval E ρ (blockD3423 F s len)↔StrokeBlock A (RawStroke3423 A P (teval E ρ F)) (teval E ρ s) (teval E ρ len):=by
  unfold blockD3423 StrokeBlock
  change (∀j,feval E (Arithmetic.push j ρ) (dlt (.var 0) (liftT len))→
    feval E (Arithmetic.push j ρ) (strokeD3423 _ _))↔_
  apply forall_congr';intro j
  rw [Arithmetic.dlt_eval E H,strokeExact3423]
  simp only [Arithmetic.teval,Arithmetic.liftT_eval];rfl
include P in
theorem endingExact3423(ρ:A.Env)(F k run:PATerm):
    feval E ρ (endingD3423 F k run)↔EndingRun A (RawStroke3423 A P (teval E ρ F)) (teval E ρ k) (teval E ρ run):=by
  unfold endingD3423 EndingRun
  rw [Arithmetic.dand_eval]
  apply and_congr
  · change (∃s,feval E (Arithmetic.push s ρ) (dand _ _))↔_
    apply exists_congr;intro s
    rw [Arithmetic.dand_eval,blockExact3423]
    simp only [Arithmetic.feval,Arithmetic.teval,Arithmetic.liftT_eval];rfl
  · change (∀s l,feval E (Arithmetic.push l (Arithmetic.push s ρ)) (dand _ _)→
       feval E (Arithmetic.push l (Arithmetic.push s ρ)) (dle _ _))↔_
    apply forall_congr';intro s;apply forall_congr';intro l
    rw [Arithmetic.dand_eval,blockExact3423,Arithmetic.dle_eval E H]
    simp only [Arithmetic.feval,Arithmetic.teval,Arithmetic.liftT_eval,and_imp];rfl
include P in
theorem maximalExact3423(ρ:A.Env)(F k mx:PATerm):
    feval E ρ (maximalD3423 F k mx)↔MaxRun A (RawStroke3423 A P (teval E ρ F)) (teval E ρ k) (teval E ρ mx):=by
  unfold maximalD3423 MaxRun
  rw [Arithmetic.dand_eval]
  apply and_congr
  · change (∃s,feval E (Arithmetic.push s ρ) (dand _ _))↔_
    apply exists_congr;intro s
    rw [Arithmetic.dand_eval,blockExact3423,Arithmetic.dle_eval E H]
    simp only [Arithmetic.teval,Arithmetic.liftT_eval];rfl
  · change (∀s l,feval E (Arithmetic.push l (Arithmetic.push s ρ)) (dand _ _)→
       feval E (Arithmetic.push l (Arithmetic.push s ρ)) (dle _ _))↔_
    apply forall_congr';intro s;apply forall_congr';intro l
    rw [Arithmetic.dand_eval,blockExact3423,Arithmetic.dle_eval E H,Arithmetic.dle_eval E H]
    simp only [Arithmetic.teval,Arithmetic.liftT_eval,and_imp];rfl

include P in
theorem symbolBit3423(n j F:A.α)(a:Nat)(hj:ltP A j n)(h:inputSymbolI M n (sc M j) (num M a) F):
    (M).bit j F↔a=2:=by
  classical
  by_cases hb:(M).bit j F
  · have hh:inputSymbolI M n (sc M j) (num M 2) F:=
      Or.inr (Or.inr ⟨j,lt_le A _ _ hj,(strictPA3085 A P _ _).mpr hj,rfl,Or.inr ⟨hb,rfl⟩⟩)
    have he:num M a=num M 2:=inputSymbolUnique3269 A P n _ _ _ F h hh
    exact ⟨fun _=>numInj2981 A P he,fun _=>hb⟩
  · have hh:inputSymbolI M n (sc M j) (num M 1) F:=
      Or.inr (Or.inr ⟨j,lt_le A _ _ hj,(strictPA3085 A P _ _).mpr hj,rfl,Or.inl ⟨hb,zero_add A C _⟩⟩)
    have he:a=1:=numInj2981 A P (inputSymbolUnique3269 A P n _ _ _ F h hh)
    subst a; simp [hb]

include P in
theorem strokeSymbols3423(n j F:A.α)(a0 a1 a2:Nat)
    (h0:1≤a0)(h0':a0≤2)(h1:1≤a1)(h1':a1≤2)(h2:1≤a2)(h2':a2≤2)
    (hb:ltP A (A.succ (A.succ (A.mul j (num M 3)))) n)
    (hS0:inputSymbolI M n (sc M (A.mul j (num M 3))) (num M a0) F)
    (hS1:inputSymbolI M n (sc M (A.succ (A.mul j (num M 3)))) (num M a1) F)
    (hS2:inputSymbolI M n (sc M (A.succ (A.succ (A.mul j (num M 3))))) (num M a2) F):
    RawStroke3423 A P F j↔tokenValue a0 a1 a2=4:=by
  let p:=A.mul j (num M 3)
  have hmid:ltP A (A.succ p) n:=lt_trans A C _ _ _ (lt_self_succ A C _) hb
  have hbase:ltP A p n:=lt_trans A C _ _ _ (lt_self_succ A C _) hmid
  unfold RawStroke3423
  change ((M).bit p F∧¬(M).bit (A.succ p) F∧¬(M).bit (A.succ (A.succ p)) F)↔_
  rw [symbolBit3423 A P n p F a0 hbase hS0,
    symbolBit3423 A P n (A.succ p) F a1 hmid hS1,
    symbolBit3423 A P n (A.succ (A.succ p)) F a2 hb hS2]
  unfold tokenValue; omega
#print axioms strokeExact3423
#print axioms blockExact3423
#print axioms endingExact3423
#print axioms maximalExact3423
#print axioms symbolBit3423
#print axioms strokeSymbols3423
end ATG.PAResearch.ROOT3423
