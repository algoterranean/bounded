import ActualRow3579
import ActualClockScan3579
namespace ATG.PAResearch.Z3579
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2549
open ATG.PAResearch.L2573 ATG.PAResearch.L2581 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3237 ATG.PAResearch.L3253 ATG.PAResearch.L3261 ATG.PAResearch.L3330 ATG.PAResearch.L3362 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def clockMove3579(m j:Nat):Nat:=if j=4 then m else 1
def OClockRows3579(raw:List Bool):Prop:=
 (∀a0 tr,a0≤3→tr≤2→StdLaneRow3579 raw 2202 12 interpreterStart3563 a0 4 tr clock3579 4 0 false (clockMove3579 0))∧
 (∀a0,a0≤3→StdLaneRow3579 raw 2202 12 clock3579 a0 4 0 clock3579 4 0 false (clockMove3579 0))∧
 (∀a0,a0≤3→StdLaneRow3579 raw 2202 12 clock3579 a0 4 1 clockBack3579 4 0 true (clockMove3579 2))∧
 (∀a0,a0≤3→StdLaneRow3579 raw 2202 12 clockBack3579 a0 4 0 clockBack3579 4 0 false (clockMove3579 2))∧
 (∀a0 w0 w1 w2,a0≤3→w0≤2→w1≤2→w2≤2→
   StdPhysicalRow3579 raw 2202 12 clockBack3579 a0 w0 w1 w2 2 2 stateCheck3579 1 (scanAt3539 w0 w1 w2 2 2) (laneMoves3555 3 2 4 2))∧
 (∀a0,a0≤3→StdLaneRow3579 raw 2202 12 clock3579 a0 4 2 clockTimeout3579 4 0 false (fun _=>1))

include P in
theorem actualClockExit3579(raw:List Bool)(a0:Nat)(n T i ip W F:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hf:Frame3378 A P (num M 2202) (num M 12) n T i (num M clockBack3579) ip W H0 V)
 (ha:a0≤3)(hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hCode:V (num M 3) (H0 (num M 3))=num M 2)(hSep:V (num M 4) (H0 (num M 4))=num M 2)
 (hTable:OClockRows3579 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ i) (num M stateCheck3579) ip W
 (atHead3555 A P (atHead3555 A P H0 3 (A.succ (H0 (num M 3)))) 4 (A.succ (H0 (num M 4)))) V:=by
 let q:=num M 2202
 let b:=num M 12
 have shape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨w0,hw0,hv0⟩:=frameScan3579 A P q b n T i (num M clockBack3579) ip W H0 V hf shape 0 (by decide)
 obtain ⟨w1,hw1,hv1⟩:=frameScan3579 A P q b n T i (num M clockBack3579) ip W H0 V hf shape 1 (by decide)
 obtain ⟨w2,hw2,hv2⟩:=frameScan3579 A P q b n T i (num M clockBack3579) ip W H0 V hf shape 2 (by decide)
 let H':=atHead3555 A P (atHead3555 A P H0 3 (A.succ (H0 (num M 3)))) 4 (A.succ (H0 (num M 4)))
 have hMove:∀j,j<5→moveI M (H0 (num M j)) (H' (num M j)) (num M (laneMoves3555 3 2 4 2 j)):=by
   intro j hj
   by_cases he:j=3
   · subst j;simp [H',atHead3555,laneMoves3555,numEq3370 A P]
     exact Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
   · by_cases hh:j=4
     · subst j;simp [H',atHead3555,laneMoves3555,numEq3370 A P]
       exact Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
     · simp [H',atHead3555,laneMoves3555,numEq3370 A P,he,hh]
       exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hNew:∀j p,ltP A j (num M 5)→leP A p T→
    (p=H0 j→V j p=laneMv3555 A P (scanAt3539 w0 w1 w2 2 2) j)∧(p≠H0 j→V j p=V j p):=by
   intro j p hj hp
   refine ⟨?_,fun _=>rfl⟩
   intro he;subst p
   obtain ⟨k,hk,hj'⟩:=finiteIndex2973 A P j 5 (lt_le A _ _ hj)
   have hlt:k<5:=by
     by_contra h
     have he:k=5:=by omega
     subst k;rw [hj'] at hj;exact lt_irrefl A C _ hj
   subst j
   rw [laneMvExact3555 A P _ k hlt]
   have he:k=0∨k=1∨k=2∨k=3∨k=4:=by omega
   rcases he with rfl|rfl|rfl|rfl|rfl <;> assumption
 exact actualPhysicalRow3579 A P raw 2202 12 clockBack3579 a0 w0 w1 w2 2 2 stateCheck3579 1
   (scanAt3539 w0 w1 w2 2 2) (laneMoves3555 3 2 4 2) n T i ip ip W F H0 H' V V
   (by decide) (by decide) hTrace hi hf hInput hIp hv0 hv1 hv2 hCode hSep
   (hTable.2.2.2.2.1 a0 w0 w1 w2 ha hw0 hw1 hw2)
   (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) hMove hNew
#print axioms actualClockExit3579
end ATG.PAResearch.Z3579
