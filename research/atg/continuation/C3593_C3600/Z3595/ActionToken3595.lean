import HistoricalSkip3587
import ActualRow3579
namespace ATG.PAResearch.Z3595
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579 ATG.PAResearch.Z3587
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def actRead3595(t i:Nat):Nat:=([588,708,827,944,1061,1178][i]?.getD 0)+t
def actLow3595(t i u:Nat):Nat:=([629,748,866,983,1100,1182][i]?.getD 0)+2*t+u
def actFinal3595(t:Nat):Nat:=if t=0 then 1190 else if t=1 then 1191 else 228
def actNext3595(t i:Nat):Nat:=if i<5 then actRead3595 t (i+1) else actFinal3595 t
def actIM3595(i a:Nat):Nat:=if i=2 then a else 1
def actMv3595(i a j:Nat):Nat:=
 if j=3 then 2 else if i=3∧j=0 then a else if i=4∧j=1 then a else if i=5∧0<a∧j=2 then 2 else 1
def actWr3595(i a w0 w1 w2 w3 w4 j:Nat):Nat:=
 if i<2∧j=i then a else if i=5∧0<a∧j=2 then a-1 else scanAt3539 w0 w1 w2 w3 w4 j
def OActionRows3595(raw:List Bool):Prop:=
 (∀t i a u,t≤2→i<6→a≤3→u<2→
  StdLaneRow3579 raw 2202 12 (actRead3595 t i) a 3 u (actLow3595 t i u) 3 0 false pairCodeMv3587)∧
 (∀t i a u v w0 w1 w2 w4,t≤2→i<6→a≤3→u<2→v<2→2*u+v≤2→w0≤2→w1≤2→w2≤2→w4≤2→
  StdPhysicalRow3579 raw 2202 12 (actLow3595 t i u) a w0 w1 w2 v w4 (actNext3595 t i)
   (actIM3595 i (2*u+v)) (actWr3595 i (2*u+v) w0 w1 w2 v w4) (actMv3595 i (2*u+v)))

theorem actStatesBound3595(t i u:Nat)(ht:t≤2)(hi:i<6)(hu:u<2):
 actRead3595 t i<2202∧actLow3595 t i u<2202∧actNext3595 t i<2202:=by
 have he:i=0∨i=1∨i=2∨i=3∨i=4∨i=5:=by omega
 have hte:t=0∨t=1∨t=2:=by omega
 rcases he with rfl|rfl|rfl|rfl|rfl|rfl <;> rcases hte with rfl|rfl|rfl <;>
   simp [actRead3595,actLow3595,actNext3595,actFinal3595] <;> omega

noncomputable def actV3595(H:A.α→A.α)(V:A.α→A.α→A.α)(i a:Nat):A.α→A.α→A.α:=
 fun j p=>if i<2∧j=num M i∧p=H j then num M a
          else if i=5∧0<a∧j=num M 2∧p=H j then num M (a-1)
          else V j p
include P in
theorem actCodePreserved3595(H:A.α→A.α)(V:A.α→A.α→A.α)(i a:Nat)(p:A.α):
 actV3595 A P H V i a (num M 3) p=V (num M 3) p:=by
 have hn:¬(i<2∧num M 3=num M i∧p=H (num M 3)):=by
   rintro ⟨hi,he,_⟩;have h:=numInj2981 A P he;omega
 have he:num M 3≠num M 2:=by intro h;have hh:=numInj2981 A P h;omega
 simp [actV3595,hn,he]
include P in
theorem actPatchHead3595(H:A.α→A.α)(V:A.α→A.α→A.α)(i a:Nat)(p:A.α):
 actV3595 A P (atHead3555 A P H 3 p) V i a=actV3595 A P H V i a:=by
 funext j z
 by_cases hj:j=num M 3
 · subst j;rw [actCodePreserved3595 A P,actCodePreserved3595 A P]
 · simp [actV3595,atHead3555,hj]

-- One original action token: actual read of 2 raw bits then original
-- write/move/input action, simultaneous code-head advance. Source-side
-- movements are actual moveI/inputMoveI relations, not assumed frames.
include P in
theorem actualActionToken3595(raw:List Bool)(t i a0 u v:Nat)
 (n T start ip ip' W F p:A.α)(H0 H':A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M 2202) (num M 12) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M 2202) (num M 12) n T start (num M (actRead3595 t i)) ip W H0 V)
 (ht:t≤2)(hi:i<6)(ha:a0≤3)(hu:u<2)(hv:v<2)(hval:2*u+v≤2)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hPay:leP A (A.succ (A.succ start)) T)
 (hH:H0 (num M 3)=p)(hHigh:V (num M 3) p=num M u)(hLow:V (num M 3) (A.succ p)=num M v)
 (hIM:inputMoveI M ip ip' (num M (actIM3595 i (2*u+v))) (sc M n))
 (hMove:∀j,j<5→moveI M (atHead3555 A P H0 3 (A.succ p) (num M j)) (H' (num M j)) (num M (actMv3595 i (2*u+v) j)))
 (hRows:OActionRows3595 raw):
 Frame3378 A P (num M 2202) (num M 12) n T (A.succ (A.succ start)) (num M (actNext3595 t i)) ip' W H'
    (actV3595 A P H0 V i (2*u+v)):=by
 obtain ⟨hS,hL,hD⟩:=actStatesBound3595 t i u ht hi hu
 have hi2:ltP A (A.succ start) T:=(succ_le_lt A C _ _).mp hPay
 have hi1:ltP A start T:=lt_trans A C _ _ _ (lt_self_succ A C _) hi2
 have hmR(z:A.α):moveI M z (A.succ z) (num M 2):=Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P]⟩)
 let H1:=atHead3555 A P H0 3 (A.succ p)
 have he:atHead3555 A P H0 3 p=H0:=by rw [←hH];exact pairHeadNoop3587 A P H0 3
 have hf1:=laneStep3579 A P raw 2202 12 (actRead3595 t i) a0 3 u (actLow3595 t i u) 3 0 false pairCodeMv3587
   n T start ip W F H0 H1 V hS (by omega) (by decide) hTrace hi1 hBase hInput hIp
   (by rw [hH];exact hHigh) (hRows.1 t i a0 u ht hi ha hu)
   (fun j _=>by simpa [he,H1,pairCodeMv3587] using laneHeadMove3555 A P H0 3 2 j p (A.succ p) (hmR p))
 have hf1':Frame3378 A P (num M 2202) (num M 12) n T (A.succ start) (num M (actLow3595 t i u)) ip W H1 V:=by
   simpa [laneV3555,scEq3005 A P] using hf1
 let q:=num M 2202
 let b:=num M 12
 have shape:=hTrace.shape (A.succ start) (lt_le A _ _ hi2)
 obtain ⟨w0,hw0,hv0⟩:=frameScan3579 A P q b n T (A.succ start) (num M (actLow3595 t i u)) ip W H1 V hf1' shape 0 (by decide)
 obtain ⟨w1,hw1,hv1⟩:=frameScan3579 A P q b n T (A.succ start) (num M (actLow3595 t i u)) ip W H1 V hf1' shape 1 (by decide)
 obtain ⟨w2,hw2,hv2⟩:=frameScan3579 A P q b n T (A.succ start) (num M (actLow3595 t i u)) ip W H1 V hf1' shape 2 (by decide)
 obtain ⟨w4,hw4,hv4⟩:=frameScan3579 A P q b n T (A.succ start) (num M (actLow3595 t i u)) ip W H1 V hf1' shape 4 (by decide)
 have hv3:V (num M 3) (H1 (num M 3))=num M v:=by simpa [H1,atHead3555] using hLow
 have hNew:∀j z,ltP A j (num M 5)→leP A z T→
   (z=H1 j→actV3595 A P H1 V i (2*u+v) j z=laneMv3555 A P (actWr3595 i (2*u+v) w0 w1 w2 v w4) j)∧
   (z≠H1 j→actV3595 A P H1 V i (2*u+v) j z=V j z):=by
   intro j z hj hz
   refine ⟨?_,fun he=>by simp [actV3595,he]⟩
   intro he;subst z
   obtain ⟨k,hk,hj'⟩:=finiteIndex2973 A P j 5 (lt_le A _ _ hj)
   have hlt:k<5:=by
     by_contra h;have he:k=5:=by omega
     subst k;rw [hj'] at hj;exact lt_irrefl A C _ hj
   subst j;rw [laneMvExact3555 A P _ k hlt]
   have he:k=0∨k=1∨k=2∨k=3∨k=4:=by omega
   rcases he with rfl|rfl|rfl|rfl|rfl <;>
     simp [actV3595,actWr3595,scanAt3539,numEq3370 A P,hv0,hv1,hv2,hv3,hv4] <;> split <;> simp_all <;> split <;> simp_all
 have hf2:=actualPhysicalRow3579 A P raw 2202 12 (actLow3595 t i u) a0 w0 w1 w2 v w4 (actNext3595 t i)
   (actIM3595 i (2*u+v)) (actWr3595 i (2*u+v) w0 w1 w2 v w4) (actMv3595 i (2*u+v))
   n T (A.succ start) ip ip' W F H1 H' V (actV3595 A P H1 V i (2*u+v))
   hL (by omega) hTrace hi2 hf1' hInput hIp hv0 hv1 hv2 hv3 hv4
   (hRows.2 t i a0 u v w0 w1 w2 w4 ht hi ha hu hv hval hw0 hw1 hw2 hw4) hIM hMove hNew
 rw [actPatchHead3595 A P] at hf2
 exact hf2
#print axioms actStatesBound3595
#print axioms actCodePreserved3595
#print axioms actPatchHead3595
#print axioms actualActionToken3595
end ATG.PAResearch.Z3595
