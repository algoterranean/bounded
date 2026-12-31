import ActionToken3595
namespace ATG.PAResearch.Z3595
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
def destRead3595(t:Nat):Nat:=390+t
def destLow3595(t u:Nat):Nat:=467+2*t+u
def rewState3595(t:Nat):Nat:=511+t
def ODestRows3595(raw:List Bool):Prop:=
 (∀t a u,t≤2→a≤3→u<2→StdLaneRow3579 raw 2202 12 (destRead3595 t) a 3 u (destLow3595 t u) 3 0 false pairCodeMv3587)∧
 (∀a,a≤3→StdLaneRow3579 raw 2202 12 (destLow3595 0 0) a 3 1 (destRead3595 0) 4 1 true (laneMoves3555 3 2 4 2))∧
 (∀t a,t≤2→a≤3→StdLaneRow3579 raw 2202 12 (destLow3595 t 1) a 3 0 (rewState3595 t) 4 0 true (laneMoves3555 3 2 4 0))∧
 (∀t a,t≤2→a≤3→StdLaneRow3579 raw 2202 12 (rewState3595 t) a 4 1 (rewState3595 t) 4 0 false (fun j=>if j=4 then 0 else 1))∧
 (∀t a,t≤2→a≤3→StdLaneRow3579 raw 2202 12 (rewState3595 t) a 4 2 (actRead3595 t 0) 4 0 false (fun _=>1))
noncomputable def destPatch3595(V:A.α→A.α→A.α)(y:A.α)(wr:Nat):A.α→A.α→A.α:=
 fun j p=>if j=num M 4∧p=y then num M wr else V j p
-- A selected destination token. Either a live unary stroke (01) writing
-- state1 and moving state head right, or terminator (10) writing state0
-- and moving state head one left. Exact paired physical code consumption.
include P in
theorem actualDestToken3595(raw:List Bool)(t a0 u v dst wr m4:Nat)(n T start ip W F p y y':A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (destRead3595 t)) ip W H0 V)
 (ht:t≤2)(ha:a0≤3)(hu:u<2)(hd:dst≤2203)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (A.succ (A.succ start)) T)
 (hH3:H0 (num M 3)=p)(hH4:H0 (num M 4)=y)(hHigh:V (num M 3) p=num M u)(hLow:V (num M 3) (A.succ p)=num M v)
 (hMove4:moveI M y y' (num M m4))(hRows:ODestRows3595 raw)
 (hLowRow:StdLaneRow3579 raw 2202 12 (destLow3595 t u) a0 3 v dst 4 wr true (laneMoves3555 3 2 4 m4)):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ (A.succ start)) (num M dst) ip W
 (atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ p))) 4 y') (destPatch3595 A P V y wr):=by
 have hD:destRead3595 t<2202:=by unfold destRead3595;omega
 have hL:destLow3595 t u<2202:=by unfold destLow3595;omega
 have hi2:ltP A (A.succ start) T:=(succ_le_lt A C _ _).mp hPay
 have hi:ltP A start T:=lt_trans A C _ _ _ (lt_self_succ A C _) hi2
 have hmR(z:A.α):moveI M z (A.succ z) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 let H1:=atHead3555 A P H0 3 (A.succ p)
 have he:atHead3555 A P H0 3 p=H0:=by rw [←hH3];exact pairHeadNoop3587 A P H0 3
 have hf1:=laneStep3579 A P raw 2202 12 (destRead3595 t) a0 3 u (destLow3595 t u) 3 0 false pairCodeMv3587
   n T start ip W F H0 H1 V hD (by omega) (by decide) hTrace hi hBase hInput hIp
   (by rw [hH3];exact hHigh) (hRows.1 t a0 u ht ha hu)
   (fun j _=>by simpa [he,H1,pairCodeMv3587] using laneHeadMove3555 A P H0 3 2 j p (A.succ p) (hmR p))
 have hf1':Frame3378 A P (num M 2202) (num M 12) n T (A.succ start) (num M (destLow3595 t u)) ip W H1 V:=by
   simpa [laneV3555,scEq3005 A P] using hf1
 let H2:=atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ p))) 4 y'
 have hmv:∀j,j<5→moveI M (H1 (num M j)) (H2 (num M j)) (num M (laneMoves3555 3 2 4 m4 j)):=by
   intro j hj
   by_cases h3:j=3
   · subst j;simpa [H1,H2,atHead3555,numEq3370 A P,laneMoves3555] using hmR (A.succ p)
   · by_cases h4:j=4
     · subst j;simpa [H1,H2,atHead3555,numEq3370 A P,laneMoves3555,hH4] using hMove4
     · simp [H1,H2,atHead3555,numEq3370 A P,laneMoves3555,h3,h4]
       exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hf2:=laneStep3579 A P raw 2202 12 (destLow3595 t u) a0 3 v dst 4 wr true (laneMoves3555 3 2 4 m4)
   n T (A.succ start) ip W F H1 H2 V hL hd (by decide) hTrace hi2 hf1' hInput hIp
   (by simpa [H1,atHead3555] using hLow) hLowRow hmv
 have hV:laneV3555 A P H1 V 4 wr true=destPatch3595 A P V y wr:=by
   funext j z
   by_cases hj:j=num M 4
   · subst j;simp [laneV3555,destPatch3595,H1,atHead3555,numEq3370 A P,hH4]
   · simp [laneV3555,destPatch3595,hj]
 rw [scEq3005 A P,hV] at hf2
 exact hf2
#print axioms actualDestToken3595
end ATG.PAResearch.Z3595
