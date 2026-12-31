import TokenChain3587
namespace ATG.PAResearch.Z3587
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2541 ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.L3229 ATG.PAResearch.L3245 ATG.PAResearch.L3253 ATG.PAResearch.L3370 ATG.PAResearch.L3378 ATG.PAResearch.Z3539 ATG.PAResearch.Z3555 ATG.PAResearch.Z3579
open ATG.TwoSorted PaperI.NativeFormula
open scoped Classical
set_option maxRecDepth 20000
set_option maxHeartbeats 18000000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

def afterTag3587(x:A.α):A.α:=A.succ (A.succ x)
def afterDest3587(x d:A.α):A.α:=pairPos3587 A (afterTag3587 A x) d
def actionBase3587(x d:A.α):A.α:=afterTag3587 A (afterDest3587 A x d)
noncomputable def lastAction3587(x d:A.α):A.α:=pairPos3587 A (actionBase3587 A x d) (num M 5)
noncomputable def skipEnd3587(x d:A.α):A.α:=afterTag3587 A (lastAction3587 A P x d)
include P in
theorem skipEndExact3587(x d:A.α):
 skipEnd3587 A P x d=A.add x (A.add (A.add d d) (num M 16)):=by
 unfold skipEnd3587 lastAction3587 actionBase3587 afterDest3587 afterTag3587 pairPos3587
 rw [←numAdd2973 A P 5 5]
 -- six successors from the tag+delimiter+last action, and ten
 -- from first five action tokens.
 have h:num M 16=A.succ (A.succ (A.succ (A.succ (A.succ (A.succ (num M 10)))))):=by
   rw [numSucc2973 A P 15,numSucc2973 A P 14,numSucc2973 A P 13,numSucc2973 A P 12,numSucc2973 A P 11,numSucc2973 A P 10]
 rw [h]
 simp only [(C).addS,succ_add A C,add_assoc A C]
-- Paid size of all partial phases follows from the actual final-row horizon.
include P in
theorem skipPrefixPaid3587(x d T:A.α)(h:leP A (skipEnd3587 A P x d) T):
 leP A (afterTag3587 A x) T∧leP A (afterDest3587 A x d) T∧
 leP A (actionBase3587 A x d) T∧leP A (lastAction3587 A P x d) T:=by
 have h4:leP A (lastAction3587 A P x d) T:=le_trans A C _ _ _
   (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))) h
 have h3:leP A (actionBase3587 A x d) T:=le_trans A C _ _ _ (add_ge_left A _ _) h4
 have h2:leP A (afterDest3587 A x d) T:=le_trans A C _ _ _
   (lt_le A _ _ (lt_trans A C _ _ _ (lt_self_succ A C _) (lt_self_succ A C _))) h3
 have h1:leP A (afterTag3587 A x) T:=le_trans A C _ _ _ (add_ge_left A _ _) h2
 exact ⟨h1,h2,h3,h4⟩

-- State plan for one actual skipped row. Fixed standard control state
-- numbers and raw bit certificates, one internal unary destination d.
structure SkipRowPlan3587 where
 tagS:Nat
 destS:Nat
 actionS:Nat→Nat
 nextS:Nat
 move4:Nat
def SkipPlanRows3587(raw:List Bool)(q b a0:Nat)(sp:SkipRowPlan3587):Prop:=
 sp.tagS<q∧sp.destS<q∧(∀j,j≤5→sp.actionS j<q)∧sp.nextS≤q+1∧
 (∀u v,u<2→v<2→2*u+v≤2→StdPlainToken3587 raw q b sp.tagS a0 u v sp.destS)∧
 StdPlainToken3587 raw q b sp.destS a0 0 1 sp.destS∧
 StdPlainToken3587 raw q b sp.destS a0 1 0 (sp.actionS 0)∧
 (∀j u v,j<5→u<2→v<2→2*u+v≤2→StdPlainToken3587 raw q b (sp.actionS j) a0 u v (sp.actionS (j+1)))∧
 (∀u v,u<2→v<2→2*u+v≤2→StdEchoToken3587 raw q b (sp.actionS 5) a0 u v sp.nextS sp.move4)

-- Exact physical local expanded row [tag,1^d,2,act0..act5].
-- No semantic source destination/act relation assumed.
def SkipRowLayout3587(V:A.α→A.α→A.α)(p d:A.α)(tu tv:Nat)(uu vv:Nat→Nat):Prop:=
 tu<2∧tv<2∧2*tu+tv≤2∧
 V (num M 3) p=num M tu∧V (num M 3) (A.succ p)=num M tv∧
 (∀k,ltP A k d→V (num M 3) (pairPos3587 A (afterTag3587 A p) k)=num M 0∧
   V (num M 3) (A.succ (pairPos3587 A (afterTag3587 A p) k))=num M 1)∧
 V (num M 3) (afterDest3587 A p d)=num M 1∧
 V (num M 3) (A.succ (afterDest3587 A p d))=num M 0∧
 (∀j,j≤5→uu j<2∧vv j<2∧2*uu j+vv j≤2∧
  V (num M 3) (pairPos3587 A (actionBase3587 A p d) (num M j))=num M (uu j)∧
  V (num M 3) (A.succ (pairPos3587 A (actionBase3587 A p d) (num M j)))=num M (vv j))

-- Complete skipped expanded physical row: exactly 16+2d original
-- transitions, code head increment equal to elapsed time, all tape
-- data retained. Optional state head4 advancement occurs ONLY on the
-- final low token (block completion).
include P in
theorem actualSkipRow3587(raw:List Bool)(q b a0 tu tv:Nat)(sp:SkipRowPlan3587)(uu vv:Nat→Nat)
 (n T start ip W F p d y:A.α)(H0:A.α→A.α)(V:A.α→A.α→A.α)
 (hTrace:PrefixGood3253 A P (num M q) (num M b) n T T (embedWord2973 A raw) W F)
 (hBase:Frame3378 A P (num M q) (num M b) n T start (num M sp.tagS) ip W H0 V)
 (hInput:inputSymbolI M n ip (num M a0) F)(hIp:leP A ip (sc M n))
 (hH:H0 (num M 3)=p)(hEnd:leP A (skipEnd3587 A P start d) T)
 (hLayout:SkipRowLayout3587 A P V p d tu tv uu vv)
 (hMove:moveI M (H0 (num M 4)) y (num M sp.move4))
 (hTable:SkipPlanRows3587 raw q b a0 sp):
 Frame3378 A P (num M q) (num M b) n T (skipEnd3587 A P start d) (num M sp.nextS) ip W
  (atHead3555 A P (atHead3555 A P H0 3 (skipEnd3587 A P p d)) 4 y) V:=by
 obtain ⟨ht,hd,ha,hn,hTag,hStroke,hTerm,hAct,hLast⟩:=hTable
 obtain ⟨hu,hv,htok,huBit,hvBit,hRun,hTerm1,hTerm0,hActs⟩:=hLayout
 obtain ⟨hPay1,hPay2,hPay3,hPay4⟩:=skipPrefixPaid3587 A P start d T hEnd
 let H1:=atHead3555 A P H0 3 (afterTag3587 A p)
 have hf1:=actualPlainToken3587 A P raw q b sp.tagS a0 tu tv sp.destS n T start ip W F p H0 V
   ht (by omega) hTrace hBase hInput hIp hPay1 hH huBit hvBit (hTag tu tv hu hv htok)
 have hf2:=actualTokenRun3587 A P raw q b sp.destS a0 0 1 n T (afterTag3587 A start) ip W F
   (afterTag3587 A p) d H1 V hd hTrace hf1 hInput hIp (by simp [H1,atHead3555]) hPay2 hRun hStroke
 rw [pairHeadMerge3587 A P] at hf2
 let H2:=atHead3555 A P H0 3 (afterDest3587 A p d)
 have hf3:=actualPlainToken3587 A P raw q b sp.destS a0 1 0 (sp.actionS 0) n T
   (afterDest3587 A start d) ip W F (afterDest3587 A p d) H2 V hd (by have hh:=ha 0 (by decide);omega)
   hTrace hf2 hInput hIp hPay3 (by simp [H2,atHead3555]) hTerm1 hTerm0 hTerm
 rw [pairHeadMerge3587 A P] at hf3
 let H3:=atHead3555 A P H0 3 (actionBase3587 A p d)
 have hActRead:∀j,j<5→V (num M 3) (pairPos3587 A (actionBase3587 A p d) (num M j))=num M (uu j)∧
    V (num M 3) (A.succ (pairPos3587 A (actionBase3587 A p d) (num M j)))=num M (vv j):=by
   intro j hj;exact (hActs j (by omega)).2.2.2
 have hActRows:∀j,j<5→StdPlainToken3587 raw q b (sp.actionS j) a0 (uu j) (vv j) (sp.actionS (j+1)):=by
   intro j hj;obtain ⟨h1,h2,h3,_,_⟩:=hActs j (by omega)
   exact hAct j (uu j) (vv j) hj h1 h2 h3
 have hf4:=actualPlainChain3587 A P raw q b a0 5 sp.actionS uu vv n T (actionBase3587 A start d) ip W F
   (actionBase3587 A p d) H3 V hTrace hf3 hInput hIp (by simp [H3,atHead3555]) hPay4 ha hActRead hActRows
 rw [pairHeadMerge3587 A P] at hf4
 let H4:=atHead3555 A P H0 3 (lastAction3587 A P p d)
 obtain ⟨hu5,hv5,ht5,hu5b,hv5b⟩:=hActs 5 (by decide)
 have hMove':moveI M (H4 (num M 4)) y (num M sp.move4):=by simpa [H4,atHead3555,numEq3370 A P] using hMove
 have hf5:=actualEchoToken3587 A P raw q b (sp.actionS 5) a0 (uu 5) (vv 5) sp.nextS sp.move4
   n T (lastAction3587 A P start d) ip W F (lastAction3587 A P p d) y H4 V
   (ha 5 (by decide)) hn hTrace hf4 hInput hIp hEnd (by simp [H4,atHead3555]) hu5b hv5b hMove' (hLast _ _ hu5 hv5 ht5)
 rw [pairHeadMerge3587 A P] at hf5
 exact hf5
#print axioms skipEndExact3587
#print axioms skipPrefixPaid3587
#print axioms actualSkipRow3587
end ATG.PAResearch.Z3587
