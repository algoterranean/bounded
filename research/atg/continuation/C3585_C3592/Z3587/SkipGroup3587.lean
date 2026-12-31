import SkipRow3587
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 16000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

noncomputable def skipChainPos3587(x:A.α)(ds:Nat→A.α):Nat→A.α
 | Nat.zero => x
 | Nat.succ k => skipEnd3587 A P (skipChainPos3587 x ds k) (ds k)
include P in
theorem skipEndGe3587(x d:A.α):leP A x (skipEnd3587 A P x d):=by
 rw [skipEndExact3587 A P];exact add_ge_left A _ _
include P in
theorem skipChainMono3587(x:A.α)(ds:Nat→A.α)(i j:Nat)(h:i≤j):
 leP A (skipChainPos3587 A P x ds i) (skipChainPos3587 A P x ds j):=by
 induction j with
 |zero =>
   have he:i=0:=by omega
   subst i;exact le_refl A C _
 |succ j ih =>
   by_cases he:i=j+1
   · subst i;exact le_refl A C _
   · exact le_trans A C _ _ _ (ih (by omega)) (skipEndGe3587 A P _ _)
-- Standard finite group of complete skipped rows, with each individual
-- internal unary destination handled by literal PA induction.  This can
-- serve the actual fixed 36-row skip-block control or a ≤35 target skip
-- given the exact plan sequence and physical source-row layout.
include P in
theorem actualSkipPlainGroup3587(raw:List Bool)(q b a0 r:Nat)(plans:Nat→SkipRowPlan3587)
 (tu tv:Nat→Nat)(uu vv:Nat→Nat→Nat)(ds:Nat→A.α)
 (n T start ip W F p:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M (plans 0).tagS) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 3)=p)(hEnd:leP A (skipChainPos3587 A P start ds r) T)
 (hLayout:∀j,j<r→SkipRowLayout3587 A P V (skipChainPos3587 A P p ds j) (ds j) (tu j) (tv j) (uu j) (vv j))
 (hTable:∀j,j<r→SkipPlanRows3587 raw q b a0 (plans j))
 (hLink:∀j,j<r→(plans j).nextS=(plans (j+1)).tagS)
 (hMove:∀j,j<r→(plans j).move4=1):
 Frame3378 A P (num M q) (num M b) n T (skipChainPos3587 A P start ds r) (num M (plans r).tagS) ip W
  (atHead3555 A P H0 3 (skipChainPos3587 A P p ds r)) V:=by
 have all:∀j:Nat,j≤r→Frame3378 A P (num M q) (num M b) n T (skipChainPos3587 A P start ds j)
   (num M (plans j).tagS) ip W (atHead3555 A P H0 3 (skipChainPos3587 A P p ds j)) V:=by
   intro j;induction j with
   |zero=>
     intro hj
     change Frame3378 A P (num M q) (num M b) n T start (num M (plans 0).tagS) ip W (atHead3555 A P H0 3 p) V
     rw [←hH,pairHeadNoop3587 A P];exact hBase
   |succ j ih=>
     intro hj
     have hj':j<r:=by omega
     let H:=atHead3555 A P H0 3 (skipChainPos3587 A P p ds j)
     have hPay:leP A (skipEnd3587 A P (skipChainPos3587 A P start ds j) (ds j)) T:=
       le_trans A C _ _ _ (skipChainMono3587 A P start ds (j+1) r hj) hEnd
     have hMove':moveI M (H (num M 4)) (H0 (num M 4)) (num M (plans j).move4):=by
       rw [hMove j hj'];simp [H,atHead3555,numEq3370 A P];exact Or.inr (Or.inl ⟨zero_add A C _,rfl⟩)
     have hf:=actualSkipRow3587 A P raw q b a0 (tu j) (tv j) (plans j) (uu j) (vv j) n T
       (skipChainPos3587 A P start ds j) ip W F (skipChainPos3587 A P p ds j) (ds j) (H0 (num M 4)) H V
       hTrace (ih (by omega)) hInput hIp (by simp [H,atHead3555]) hPay (hLayout j hj') hMove' (hTable j hj')
     have he:atHead3555 A P (atHead3555 A P H 3 (skipEnd3587 A P (skipChainPos3587 A P p ds j) (ds j))) 4 (H0 (num M 4))=
       atHead3555 A P H0 3 (skipChainPos3587 A P p ds (j+1)):=by
       unfold H
       rw [pairHeadMerge3587 A P,pairHeadComm3587 A P H0 3 4 _ _ (by decide),pairHeadNoop3587 A P]
       rfl
     rw [he,hLink j hj'] at hf
     exact hf
 exact all r (by omega)
-- Finish one final row that may advance unary-state head4 at the end
-- (the real block-36 return) after any finite prefix of plain skips.
include P in
theorem actualSkipGroupFinish3587(raw:List Bool)(q b a0 r:Nat)(plans:Nat→SkipRowPlan3587)
 (tu tv:Nat→Nat)(uu vv:Nat→Nat→Nat)(ds:Nat→A.α)
 (n T start ip W F p y:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M (plans 0).tagS) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 3)=p)(hEnd:leP A (skipChainPos3587 A P start ds (r+1)) T)
 (hLayout:∀j,j≤r→SkipRowLayout3587 A P V (skipChainPos3587 A P p ds j) (ds j) (tu j) (tv j) (uu j) (vv j))
 (hTable:∀j,j≤r→SkipPlanRows3587 raw q b a0 (plans j))
 (hLink:∀j,j<r→(plans j).nextS=(plans (j+1)).tagS)
 (hMove:∀j,j<r→(plans j).move4=1)
 (hFinalMove:moveI M (H0 (num M 4)) y (num M (plans r).move4)):
 Frame3378 A P (num M q) (num M b) n T (skipChainPos3587 A P start ds (r+1)) (num M (plans r).nextS) ip W
  (atHead3555 A P (atHead3555 A P H0 3 (skipChainPos3587 A P p ds (r+1))) 4 y) V:=by
 have hPrefix:leP A (skipChainPos3587 A P start ds r) T:=
   le_trans A C _ _ _ (skipChainMono3587 A P start ds r (r+1) (by omega)) hEnd
 have hf:=actualSkipPlainGroup3587 A P raw q b a0 r plans tu tv uu vv ds n T start ip W F p H0 V
   hTrace hBase hInput hIp hH hPrefix (fun j hj=>hLayout j (by omega)) (fun j hj=>hTable j (by omega)) hLink hMove
 let H:=atHead3555 A P H0 3 (skipChainPos3587 A P p ds r)
 have hMove':moveI M (H (num M 4)) y (num M (plans r).move4):=by
   simpa [H,atHead3555,numEq3370 A P] using hFinalMove
 have hf':=actualSkipRow3587 A P raw q b a0 (tu r) (tv r) (plans r) (uu r) (vv r) n T
   (skipChainPos3587 A P start ds r) ip W F (skipChainPos3587 A P p ds r) (ds r) y H V
   hTrace hf hInput hIp (by simp [H,atHead3555]) hEnd (hLayout r (by omega)) hMove' (hTable r (by omega))
 rw [pairHeadMerge3587 A P] at hf'
 exact hf'
#print axioms skipEndGe3587
#print axioms skipChainMono3587
#print axioms actualSkipPlainGroup3587
#print axioms actualSkipGroupFinish3587
end ATG.PAResearch.Z3587
