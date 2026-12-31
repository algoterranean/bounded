import StateCheck3579
namespace ATG.PAResearch.Z3579
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def selectedTag3579:Nat:=234
def lowTag3579(t:Nat):Nat:=273+t
def eraseState3579(t:Nat):Nat:=349+t
def OTagRows3579(raw:List Bool):Prop:=
 (∀a t,a≤3→t<2→StdLaneRow3579 raw 2202 12 selectedTag3579 a 3 t (lowTag3579 t) 3 0 false (fun j=>if j=3 then 2 else 1))∧
 (∀a u v,a≤3→u<2→v<2→2*u+v≤2→StdLaneRow3579 raw 2202 12 (lowTag3579 u) a 3 v (eraseState3579 (2*u+v)) 3 0 false (laneMoves3555 3 2 4 0))

include P in
theorem actualTagRead3579(raw:List Bool)(a0 u v:Nat)(n T start ip W F x y:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M selectedTag3579) ip W H0 V)
 (ha:a0≤3)(hu:u<2)(hv:v<2)(ht:2*u+v≤2)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (A.succ (A.succ start)) T)
 (hH3:H0 (num M 3)=x)(hH4:H0 (num M 4)=A.succ y)
 (hHigh:V (num M 3) x=num M u)(hLow:V (num M 3) (A.succ x)=num M v)
 (hTable:OTagRows3579 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ (A.succ start)) (num M (eraseState3579 (2*u+v))) ip W
 (atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ x))) 4 y) V:=by
 have hi2:ltP A (A.succ start) T:=(succ_le_lt A C _ _).mp hPay
 have hi:ltP A start T:=lt_trans A C _ _ _ (lt_self_succ A C _) hi2
 have hLowBound:lowTag3579 u<2202:=by unfold lowTag3579;omega
 have hEraseBound:eraseState3579 (2*u+v)<2202:=by unfold eraseState3579;omega
 have hmR(z:A.α):moveI M z (A.succ z) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 have hmL(z:A.α):moveI M (A.succ z) z (num M 0):=Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P])⟩
 let H1:=atHead3555 A P H0 3 (A.succ x)
 have he:atHead3555 A P H0 3 x=H0:=by funext j;by_cases hj:j=num M 3 <;> simp [atHead3555,hj,hH3]
 have hf1:=laneStep3579 A P raw 2202 12 selectedTag3579 a0 3 u (lowTag3579 u) 3 0 false (fun j=>if j=3 then 2 else 1)
   n T start ip W F H0 H1 V (by decide) (by omega) (by decide) hTrace hi hBase hInput hIp
   (by rw [hH3];exact hHigh) (hTable.1 a0 u ha hu)
   (fun j _=>by simpa [he,H1] using laneHeadMove3555 A P H0 3 2 j x (A.succ x) (hmR x))
 have hf1':Frame3378 A P (num M 2202) (num M 12) n T (A.succ start) (num M (lowTag3579 u)) ip W H1 V:=by simpa [laneV3555,scEq3005 A P] using hf1
 let H2:=atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ x))) 4 y
 have hm:∀j,j<5→moveI M (H1 (num M j)) (H2 (num M j)) (num M (laneMoves3555 3 2 4 0 j)):=by
   intro j hj
   by_cases h3:j=3
   · subst j;simpa [H1,H2,atHead3555,numEq3370 A P,laneMoves3555] using hmR (A.succ x)
   · by_cases h4:j=4
     · subst j;simpa [H1,H2,atHead3555,numEq3370 A P,laneMoves3555,hH4] using hmL y
     · simp [H1,H2,atHead3555,numEq3370 A P,laneMoves3555,h3,h4]
       exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hf2:=laneStep3579 A P raw 2202 12 (lowTag3579 u) a0 3 v (eraseState3579 (2*u+v)) 3 0 false (laneMoves3555 3 2 4 0)
   n T (A.succ start) ip W F H1 H2 V hLowBound (by omega) (by decide) hTrace hi2 hf1' hInput hIp
   (by simpa [H1,atHead3555] using hLow) (hTable.2 a0 u v ha hu hv ht) hm
 simpa [laneV3555,scEq3005 A P] using hf2
#print axioms actualTagRead3579
end ATG.PAResearch.Z3579
