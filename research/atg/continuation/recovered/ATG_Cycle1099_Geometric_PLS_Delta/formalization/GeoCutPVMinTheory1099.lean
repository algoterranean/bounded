import GeoCutPVNeighbor1099
import GeoCutPVSentence1099

/-! The literal cost-minimum axiom for the untaged rank-one cut search.
    The finite universal correctness laws below are standard-true. Their
    conjunction plus the actual Σ₁ᵇ-minimum instance entails cutStatement
    in every structure, not only standard instances. Textbook T₂¹ + the
    true universal PV theory supplies these premises. Bare T₂¹ internal
    derivations of the correctness laws are not claimed. -/
namespace ATG.GeoCutPVMinTheory1099
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVCompare ATG.BinaryPVSelect ATG.BinaryPVNamedPower
open ATG.GeoSISPVSums1097 ATG.GeoCutPVSum1099 ATG.GeoSISLift1095
open ATG.GeoCutPVVerify1099 ATG.GeoCutPVCorr1099 ATG.GeoCutPVCost1099 ATG.GeoCutPVNeighbor1099
open ATG.GeoCutPVSentence1099 ATG.GeoLOCBoundedMin1098
noncomputable section
set_option maxHeartbeats 4000000

def liftCode : Code 4:=.compose (chooseT legalT (.app corrCode ![.var 1,.var 2,.var 3]) z)

theorem liftCode_exact (q n a s:Nat):evalCode liftCode ![q,n,a,s]=
    if LegalCut q n a then evalCode corrCode ![n,a,s] else 0:=by
  change evalTerm (chooseT legalT (.app corrCode ![.var 1,.var 2,.var 3]) z) ![q,n,a,s]=_
  rw [chooseTerm_exact]
  change (if evalTerm legalT ![q,n,a,s]=0 then 0 else evalCode corrCode (fun j=>evalTerm (![.var 1,.var 2,.var 3] j) ![q,n,a,s]))=_
  rw [eval_vec3]
  change (if evalTerm legalT ![q,n,a,s]=0 then 0 else evalCode corrCode ![n,a,s])=_
  by_cases h:LegalCut q n a
  · rw [if_pos h,(legalT_exact _ _ _ _).mpr h]; simp
  · have hz:evalTerm legalT ![q,n,a,s]=0:=by
      have hb:=legalT_bound q n a s
      have he:evalTerm legalT ![q,n,a,s]≠1:=fun h1=>h ((legalT_exact _ _ _ _).mp h1)
      omega
    simp [h,hz]

theorem liftCode_bound (q n a s:Nat):evalCode liftCode ![q,n,a,s]≤2^a.size:=by
  rw [liftCode_exact]
  by_cases h:LegalCut q n a
  · rw [if_pos h]
    exact (Nat.size_le.mp ((corrCode_size _ _ _).trans (legal_square_clock h))).le
  · simp [h]

theorem liftCode_accept (q n a s:Nat)(hm:score q n a s≤score q n a (evalCode nextCode ![q,n,a,s])):
    evalCode cutVerifierCode ![q,n,a,evalCode liftCode ![q,n,a,s]]=1:=by
  rw [liftCode_exact]
  by_cases h:LegalCut q n a
  · rw [if_pos h]; exact no_strict_improvement_accept _ _ _ _ h hm
  · rw [if_neg h]; exact (cutVerifier_exact _ _ _ _).mpr (by simp [h])

theorem cost_bound_all (q n a s:Nat):evalCode costCode ![q,n,a,s]≤(n*n+1)*(a+1):=by
  change evalTerm (sumT costEntryT (.var 2) (mul (.var 1) (.var 1)) (costBoundT (.var 1) (.var 2))) ![q,n,a,s]≤_
  rw [sumT_exact]
  change (if (n*n+1)*(a+1)=0 then 0 else _%((n*n+1)*(a+1)))≤_
  split
  · omega
  · exact Nat.le_of_lt (Nat.mod_lt _ (Nat.mul_pos (by omega) (by omega)))

/-- Literal parameter order is [a,n,q], candidate added at index zero. -/
def candidateBound : Term 3:=sh (.var 0) one
def valueBound : Term 3:=costBoundT (.var 1) (.var 0)
def reorder (c:Code 4):Code 4:=.compose (.app c ![.var 3,.var 2,.var 1,.var 0])
def C : Code 4:=reorder costCode
def N : Code 4:=reorder nextCode
def L : Code 4:=reorder liftCode
def R : Code 4:=reorder cutVerifierCode

def candidateTerm (p:Code 4):Term 4:=.app p Term.var
def replacedTerm (p t:Code 4):Term 4:=.app p (Fin.cases (candidateTerm t) (fun j=>.var j.succ))

def seedLaw : Form 3:=.le z candidateBound
def costLaw : Form 3:=.all (.imp (.le (.var 0) (weaken candidateBound)) (.le (candidateTerm C) (weaken valueBound)))
def nextLaw : Form 3:=.all (.imp (.le (.var 0) (weaken candidateBound)) (.le (candidateTerm N) (weaken candidateBound)))
def liftLaw : Form 3:=.all (.imp (.le (.var 0) (weaken candidateBound))
  (.imp (.le (candidateTerm C) (replacedTerm C N))
    (.and (.le (candidateTerm L) (weaken candidateBound)) (.eq (replacedTerm R L) (weaken one)))))
def universalLaws : Form 3:=.and seedLaw (.and costLaw (.and nextLaw liftLaw))
def literalMinimum : Form 3:=minimumInstance candidateBound valueBound C
def literalGoal : Form 3:=rankTotal candidateBound R

theorem candidate_value (M:Structure)(x:Env M 3)(s:M.Carrier)(p:Code 4):
    value M (candidateTerm p) (extend s x)=M.func p (extend s x):=rfl

theorem replaced_value (M:Structure)(x:Env M 3)(s:M.Carrier)(p t:Code 4):
    value M (replacedTerm p t) (extend s x)=M.func p (extend (M.func t (extend s x)) x):=by
  change M.func p _=_
  congr 1
  funext j; cases j using Fin.cases <;> rfl

theorem laws_sem (M:Structure)(x:Env M 3):Holds M x universalLaws↔
    M.le (value M z x) (value M candidateBound x) ∧
    (∀ s:M.Carrier,M.le s (value M candidateBound x)→M.le (M.func C (extend s x)) (value M valueBound x)) ∧
    (∀ s:M.Carrier,M.le s (value M candidateBound x)→M.le (M.func N (extend s x)) (value M candidateBound x)) ∧
    (∀ s:M.Carrier,M.le s (value M candidateBound x)→
      M.le (M.func C (extend s x)) (M.func C (extend (M.func N (extend s x)) x))→
      M.le (M.func L (extend s x)) (value M candidateBound x) ∧
      M.func R (extend (M.func L (extend s x)) x)=value M one x):=by
  simp only [universalLaws,seedLaw,costLaw,nextLaw,liftLaw,Holds,value_weaken,candidate_value,replaced_value,value]
  rfl

theorem reorder_eval (c:Code 4)(a n q s:Nat):evalCode (reorder c) ![s,a,n,q]=evalCode c ![q,n,a,s]:=by
  change evalCode c (fun j=>evalTerm (![.var 3,.var 2,.var 1,.var 0] j) ![s,a,n,q])=_
  rw [eval_vec4]; rfl

theorem universalLaws_standard (x:Env standardStructure 3):Holds standardStructure x universalLaws:=by
  apply (laws_sem standardStructure x).mpr
  let a:Nat:=x 0; let n:Nat:=x 1; let q:Nat:=x 2
  have hx:x=![a,n,q]:=by funext j; fin_cases j <;> rfl
  rw [hx]
  have hB:value standardStructure candidateBound ![a,n,q]=(2^a.size:Nat):=by
    rw [standard_value]; change 2^(a.size*Nat.size 1)=_; simp
  have hU:value standardStructure valueBound ![a,n,q]=(n*n+1)*(a+1):=rfl
  have h0:value standardStructure z ![a,n,q]=(0:Nat):=rfl
  have h1:value standardStructure one ![a,n,q]=(1:Nat):=rfl
  rw [hB,hU,h0,h1]
  refine ⟨Nat.zero_le _,?_,?_,?_⟩
  · intro s hs
    change evalCode (reorder costCode) ![s,a,n,q]≤_
    rw [reorder_eval]; exact cost_bound_all _ _ _ _
  · intro s hs
    change evalCode (reorder nextCode) ![s,a,n,q]≤_
    rw [reorder_eval]; exact nextCode_bound _ _ _ _ hs
  · intro s hs hmin
    change evalCode (reorder costCode) ![s,a,n,q]≤evalCode (reorder costCode) ![evalCode (reorder nextCode) ![s,a,n,q],a,n,q] at hmin
    rw [reorder_eval,reorder_eval,reorder_eval] at hmin
    change evalCode (reorder liftCode) ![s,a,n,q]≤_ ∧
      evalCode (reorder cutVerifierCode) ![evalCode (reorder liftCode) ![s,a,n,q],a,n,q]=1
    simp only [reorder_eval]
    exact ⟨liftCode_bound _ _ _ _,liftCode_accept _ _ _ _ hmin⟩

theorem literal_minimum_implies_goal (M:Structure)(x:Env M 3)
    (hlaws:Holds M x universalLaws)(hmin:Holds M x literalMinimum):Holds M x literalGoal:=by
  obtain ⟨hs,hC,hN,hL⟩:=(laws_sem M x).mp hlaws
  exact min_implies_rank M x candidateBound valueBound candidateBound N C R hmin
    ⟨value M z x,hs⟩ hN hC (fun s hB hopt=>⟨M.func L (extend s x),(hL s hB hopt).1,(hL s hB hopt).2⟩)

/-- A true universal reordering axiom; it is made explicit because an
    arbitrary structure need not interpret composed symbols compositionally. -/
def reorderLaw : Form 3:=.all (.eq (candidateTerm R) (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]))

theorem reorderLaw_standard (x:Env standardStructure 3):Holds standardStructure x reorderLaw:=by
  intro w
  change Nat at w
  let a:Nat:=x 0; let n:Nat:=x 1; let q:Nat:=x 2
  have hx:x=![a,n,q]:=by funext j; fin_cases j <;> rfl
  change value standardStructure (candidateTerm R) (extend w x)=
    value standardStructure (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) (extend w x)
  rw [standard_value,standard_value,hx]
  have he:extend w (![a,n,q]:Args 3)=![w,a,n,q]:=by funext j; fin_cases j <;> rfl
  rw [he]
  change evalCode (reorder cutVerifierCode) ![w,a,n,q]=evalCode cutVerifierCode (fun j=>evalTerm (![.var 3,.var 2,.var 1,.var 0] j) ![w,a,n,q])
  rw [eval_vec4]
  exact reorder_eval _ _ _ _ _

def close3 (p:Form 3):Form 0:=.all (.all (.all p))
def closedLaws : Form 0:=close3 (.and universalLaws reorderLaw)
def closedMin : Form 0:=close3 literalMinimum

theorem closedLaws_standard:Holds standardStructure Fin.elim0 closedLaws:=by
  intro q n a
  exact ⟨universalLaws_standard _,reorderLaw_standard _⟩

/-- Literal model-level upper theorem. Only a true universal sentence and
    one Σ₁ᵇ minimum instance are needed for the original cut sentence. -/
theorem closed_min_implies_cutStatement (M:Structure)
    (hL:Holds M Fin.elim0 closedLaws)(hM:Holds M Fin.elim0 closedMin):
    Holds M Fin.elim0 cutStatement:=by
  intro q n a
  let x:=extend a (extend n (extend q (Fin.elim0:Env M 0)))
  have hgoal:=literal_minimum_implies_goal M x (hL q n a).1 (hM q n a)
  obtain ⟨w,hw,hv⟩:=(rankTotal_sem M x candidateBound R).mp hgoal
  have hone:value M (one:Term 4) (extend w x)=value M (one:Term 3) x:=by
    change M.func .succ _=M.func .succ _
    congr 1
    funext i
    change M.func .zero _=M.func .zero _
    congr 1
    funext j; exact Fin.elim0 j
  have hb:value M (sh (.var 1) one) (extend w x)=value M candidateBound x:=by
    change M.func .smash _=M.func .smash _
    congr 1
    funext i; fin_cases i
    · rfl
    · exact hone
  refine ⟨w,?_,?_⟩
  · change M.le w (value M (sh (.var 1) one) (extend w x))
    rw [hb]; exact hw
  · have he: value M (candidateTerm R) (extend w x)=
        value M (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) (extend w x):=(hL q n a).2 w
    rw [candidate_value] at he
    change value M (.app cutVerifierCode ![.var 3,.var 2,.var 1,.var 0]) (extend w x)=value M one (extend w x)
    rw [←he,hv,hone]

#print axioms closedLaws_standard
#print axioms closed_min_implies_cutStatement
#print axioms universalLaws_standard
#print axioms literal_minimum_implies_goal
end
end ATG.GeoCutPVMinTheory1099
