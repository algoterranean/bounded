import TagRead3579
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3547 ATG.PAResearch.Z3555 ATG.PAResearch.Z3563 ATG.PAResearch.Z3579
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 14000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def pairCodeMv3587(j:Nat):Nat:=if j=3 then 2 else 1
def StdEchoToken3587(raw:List Bool)(q b s a0 u v dst m4:Nat):Prop:=
 ∃mid:Nat,mid<q∧
 StdLaneRow3579 raw q b s a0 3 u mid 3 0 false pairCodeMv3587∧
 StdLaneRow3579 raw q b mid a0 3 v dst 3 0 false (laneMoves3555 3 2 4 m4)
def StdPlainToken3587(raw:List Bool)(q b s a0 u v dst:Nat):Prop:=
 StdEchoToken3587 raw q b s a0 u v dst 1
include P in
theorem pairHeadNoop3587(H:A.α→A.α)(lane:Nat):atHead3555 A P H lane (H (num M lane))=H:=by
 funext j;by_cases h:j=num M lane
 · subst j;simp [atHead3555]
 · simp [atHead3555,h]
include P in
theorem pairHeadMerge3587(H:A.α→A.α)(lane:Nat)(x y:A.α):
 atHead3555 A P (atHead3555 A P H lane x) lane y=atHead3555 A P H lane y:=by
 funext j;by_cases h:j=num M lane <;> simp [atHead3555,h]
include P in
theorem pairHeadComm3587(H:A.α→A.α)(j k:Nat)(x y:A.α)(h:j≠k):
 atHead3555 A P (atHead3555 A P H j x) k y=atHead3555 A P (atHead3555 A P H k y) j x:=by
 funext z
 have hn:num M j≠num M k:=fun he=>h (numInj2981 A P he)
 by_cases he:z=num M j
 · subst z;simp [atHead3555,hn]
 · by_cases hk:z=num M k
   · subst z;simp [atHead3555,he]
   · simp [atHead3555,he,hk]

-- Two actual physical rows consuming one binary-coded token with code
-- head movement right twice, optionally moving state head4 after low.
-- The actual input pointer can be anywhere; all work cells echo.
include P in
theorem actualEchoToken3587(raw:List Bool)(q b s a0 u v dst m4:Nat)(n T start ip W F p y:A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hs:s<q)(hd:dst≤q+1)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M s) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (A.succ (A.succ start)) T)
 (hH:H0 (num M 3)=p)(hHigh:V (num M 3) p=num M u)(hLow:V (num M 3) (A.succ p)=num M v)
 (hMove4:moveI M (H0 (num M 4)) y (num M m4))(hTable:StdEchoToken3587 raw q b s a0 u v dst m4):
 Frame3378 A P (num M q) (num M b) n T (A.succ (A.succ start)) (num M dst) ip W
 (atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ p))) 4 y) V:=by
 obtain ⟨mid,hm,hT1,hT2⟩:=hTable
 have hi2:ltP A (A.succ start) T:=(succ_le_lt A C _ _).mp hPay
 have hi:ltP A start T:=lt_trans A C _ _ _ (lt_self_succ A C _) hi2
 have hmR(z:A.α):moveI M z (A.succ z) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 let H1:=atHead3555 A P H0 3 (A.succ p)
 have he:atHead3555 A P H0 3 p=H0:=by rw [←hH];exact pairHeadNoop3587 A P H0 3
 have hf1:=laneStep3579 A P raw q b s a0 3 u mid 3 0 false pairCodeMv3587
   n T start ip W F H0 H1 V hs (by omega) (by decide) hTrace hi hBase hInput hIp
   (by rw [hH];exact hHigh) hT1
   (fun j _=>by simpa [he,H1,pairCodeMv3587] using laneHeadMove3555 A P H0 3 2 j p (A.succ p) (hmR p))
 have hf1':Frame3378 A P (num M q) (num M b) n T (A.succ start) (num M mid) ip W H1 V:=by simpa [laneV3555,scEq3005 A P] using hf1
 let H2:=atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ p))) 4 y
 have hmv:∀j,j<5→moveI M (H1 (num M j)) (H2 (num M j)) (num M (laneMoves3555 3 2 4 m4 j)):=by
   intro j hj
   by_cases h3:j=3
   · subst j;simpa [H1,H2,atHead3555,numEq3370 A P,laneMoves3555] using hmR (A.succ p)
   · by_cases h4:j=4
     · subst j;simpa [H1,H2,atHead3555,numEq3370 A P,laneMoves3555] using hMove4
     · simp [H1,H2,atHead3555,numEq3370 A P,laneMoves3555,h3,h4]
       exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
 have hf2:=laneStep3579 A P raw q b mid a0 3 v dst 3 0 false (laneMoves3555 3 2 4 m4)
   n T (A.succ start) ip W F H1 H2 V hm hd (by decide) hTrace hi2 hf1' hInput hIp
   (by simpa [H1,atHead3555] using hLow) hT2 hmv
 simpa [laneV3555,scEq3005 A P] using hf2

include P in
theorem actualPlainToken3587(raw:List Bool)(q b s a0 u v dst:Nat)(n T start ip W F p:A.α)
 (H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hs:s<q)(hd:dst≤q+1)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M s) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (A.succ (A.succ start)) T)
 (hH:H0 (num M 3)=p)(hHigh:V (num M 3) p=num M u)(hLow:V (num M 3) (A.succ p)=num M v)
 (hTable:StdPlainToken3587 raw q b s a0 u v dst):
 Frame3378 A P (num M q) (num M b) n T (A.succ (A.succ start)) (num M dst) ip W
 (atHead3555 A P H0 3 (A.succ (A.succ p))) V:=by
 have hf:=actualEchoToken3587 A P raw q b s a0 u v dst 1 n T start ip W F p (H0 (num M 4)) H0 V
   hs hd hTrace hBase hInput hIp hPay hH hHigh hLow (Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)) hTable
 have he:atHead3555 A P (atHead3555 A P H0 3 (A.succ (A.succ p))) 4 (H0 (num M 4))=
   atHead3555 A P H0 3 (A.succ (A.succ p)):=by
   rw [pairHeadComm3587 A P H0 3 4 _ _ (by decide),pairHeadNoop3587 A P]
 rw [he] at hf;exact hf
#print axioms pairHeadNoop3587
#print axioms pairHeadMerge3587
#print axioms pairHeadComm3587
#print axioms actualEchoToken3587
#print axioms actualPlainToken3587
end ATG.PAResearch.Z3587
