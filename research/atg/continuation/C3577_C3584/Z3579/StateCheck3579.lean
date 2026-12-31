import ClockRows3579
namespace ATG.PAResearch.Z3579
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3269 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def targetIndex3579(a w0 w1:Nat):Nat:=9*a+3*w0+w1
def targetState3579(a w0 w1:Nat):Nat:=
 let idx:=targetIndex3579 a w0 w1
 if idx=0 then 234 else 235+idx
def blockState3579:Nat:=235
def selectorState3579(a w0 w1 tr:Nat):Nat:=
 if tr=1 then blockState3579 else targetState3579 a w0 w1
-- Actual finite original row bits, no assumed code search semantics.
def OStateCheckRows3579(raw:List Bool):Prop:=
 ∀a w0 w1 w2 w3 tr,a≤3→w0≤2→w1≤2→w2≤2→w3≤2→tr≤1→
 StdPhysicalRow3579 raw 2202 12 stateCheck3579 a w0 w1 w2 w3 tr
  (selectorState3579 a w0 w1 tr) 1 (scanAt3539 w0 w1 w2 w3 tr) (fun _=>1)
theorem selectorBound3579(a w0 w1 tr:Nat)(ha:a≤3)(h0:w0≤2)(h1:w1≤2):selectorState3579 a w0 w1 tr<2202:=by
 unfold selectorState3579
 split
 · decide
 · unfold targetState3579 targetIndex3579
   dsimp only
   split <;> omega

include P in
theorem actualStateCheck3579(raw:List Bool)(a0 w0 w1 tr:Nat)(n T i ip W F:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hi:ltP A i T)(hf:Frame3378 A P (num M 2202) (num M 12) n T i (num M stateCheck3579) ip W H0 V)
 (ha:a0≤3)(hw0:w0≤2)(hw1:w1≤2)(htr:tr≤1)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hv0:V (num M 0) (H0 (num M 0))=num M w0)(hv1:V (num M 1) (H0 (num M 1))=num M w1)
 (hv4:V (num M 4) (H0 (num M 4))=num M tr)(hTable:OStateCheckRows3579 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ i) (num M (selectorState3579 a0 w0 w1 tr)) ip W H0 V:=by
 let q:=num M 2202
 let b:=num M 12
 have shape:=hTrace.shape i (lt_le A _ _ hi)
 obtain ⟨w2,hw2,hv2⟩:=frameScan3579 A P q b n T i (num M stateCheck3579) ip W H0 V hf shape 2 (by decide)
 obtain ⟨w3,hw3,hv3⟩:=frameScan3579 A P q b n T i (num M stateCheck3579) ip W H0 V hf shape 3 (by decide)
 have hNew:∀j p,ltP A j (num M 5)→leP A p T→
    (p=H0 j→V j p=laneMv3555 A P (scanAt3539 w0 w1 w2 w3 tr) j)∧(p≠H0 j→V j p=V j p):=by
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
 have hb:=selectorBound3579 a0 w0 w1 tr ha hw0 hw1
 exact actualPhysicalRow3579 A P raw 2202 12 stateCheck3579 a0 w0 w1 w2 w3 tr (selectorState3579 a0 w0 w1 tr) 1
   (scanAt3539 w0 w1 w2 w3 tr) (fun _=>1) n T i ip ip W F H0 H0 V V
   (by decide) (by omega) hTrace hi hf hInput hIp hv0 hv1 hv2 hv3 hv4
   (hTable a0 w0 w1 w2 w3 tr ha hw0 hw1 hw2 hw3 htr)
   (Or.inr (Or.inl ⟨(oneNum3370 A P).symm,rfl⟩)) (fun j _=>Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hNew
#print axioms selectorBound3579
#print axioms actualStateCheck3579
end ATG.PAResearch.Z3579
