import PaperIPumpingSpanSelector1076

namespace ATG.PaperIPumpingInterval1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIModEntail ATGPaperIIICNBarePow
open ATG.GuardedResourcePrograms ATG.PaperIPumpingLiteral1072 ATG.PaperIPumpingContextShift1075
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingCopyOrigin1075
set_option maxHeartbeats 3000000

def spanEnv (M:Model)(k u v x y z C N N':M.Num):NEnv M :=
  fun i=>if i=0 then k else if i=1 then u else if i=2 then v else if i=3 then x else if i=4 then y
    else if i=5 then z else if i=6 then C else if i=7 then N else N'

def spanStrings (M:Model)(P O:M.Str):SEnv M :=fun i=>if i=0 then P else O

def spanSelector : Formula :=
  let address:=free 0
  let k:=free 1
  let u:=free 2
  let v:=free 3
  let x:=free 4
  let y:=free 5
  let z:=free 6
  let C:=free 7
  let N:=free 8
  let N':=free 9
  let n':=add (add (add (add u (mul k v)) x) (mul k y)) z
  (ex N' fun t=>ex (lit 2) fun tag=>ex k fun j=>ex N fun r=>ex C fun a=>ex C fun h=>
    ex n' fun a'=>ex n' fun h'=>
    conj [lt t N',lt r N,bit (originE t tag j r) 1,bit (idxE r (lit 1) a) 0,
      bit (idxE r (lit 2) h) 0,
      or (eq address (idxE t (lit 1) a')) (eq address (idxE t (lit 2) h')),
      fun d=>subBound (fun i=>if i=0 then k d else if i=1 then u d else if i=2 then v d
        else if i=3 then x d else if i=4 then y d else if i=5 then z d else if i=6 then tag d
        else if i=7 then j d else if i=8 then a d else if i=9 then h d else if i=10 then a' d else h' d)
        id placementMatrix]) 0

def SpanDesired (M:Model)(k u v x y z C N N' address:M.Num)(P O:M.Str):Prop :=
  ∃ t,M.le t N' ∧ ∃ tag,M.le tag (nv M 2) ∧ ∃ j,M.le j k ∧ ∃ r,M.le r N ∧
  ∃ a,M.le a C ∧ ∃ h,M.le h C ∧ ∃ a',M.le a' (RepLength M k u v x y z) ∧
  ∃ h',M.le h' (RepLength M k u v x y z) ∧
    strict M t N' ∧ strict M r N ∧ M.bit (originIdx M t tag j r) O ∧ pbit M P r 1 a ∧ pbit M P r 2 h ∧
    (address=idxM M t (nv M 1) a' ∨ address=idxM M t (nv M 2) h') ∧
    Placement M k u v x y z tag j a h a' h'

theorem spanSelector_exact (M:Model)(A:BasicFacts M)(HV:Satisfies M V0.Axiom)(ss:SEnv M)
    (k u v x y z C N N' address:M.Num)(P O:M.Str):
    Eval M (push address (spanEnv M k u v x y z C N N')) (spanStrings M P O) spanSelector ↔
      SpanDesired M k u v x y z C N N' address P O :=by
  simp only [spanSelector,spanEnv,spanStrings,SpanDesired,RepLength,pbit,idxM,originIdx,
    ex,conj,idxE,originE,pair,free,lit,add,mul,bit,lt,eq,GrammarParseFormula.and,GrammarParseFormula.or,
    Eval,evalTerm,push,strict,V0.lt,numVal_eq,pairT_model,eval_subBound,if_true,if_false,
    Nat.reduceEqDiff, Nat.reduceSub, if_pos,if_neg,and_true]
  have hh (t tag j r a h a' h':M.Num) : Eval M (argEnv M k u v x y z tag j a h a' h') (spanStrings M P O) placementMatrix ↔
      Placement M k u v x y z tag j a h a' h':=placement_exact M A HV _ _ _ _ _ _ _ _ _ _ _ _ _
  constructor
  · rintro ⟨t,ht,tag,hTag,j,hj,r,hr,a,ha,h,hH,a',ha',h',hh',ht',hr',hO,hA,hB,hAddr,hPl⟩
    refine ⟨t,ht,tag,hTag,j,hj,r,hr,a,ha,h,hH,a',ha',h',hh',ht',hr',hO,hA,hB,hAddr,?_⟩
    apply (hh t tag j r a h a' h').mp
    convert hPl using 2
    funext i
    unfold subNEnv argEnv
    by_cases h0:i=0; · subst i; rfl
    by_cases h1:i=1; · subst i; rfl
    by_cases h2:i=2; · subst i; rfl
    by_cases h3:i=3; · subst i; rfl
    by_cases h4:i=4; · subst i; rfl
    by_cases h5:i=5; · subst i; rfl
    by_cases h6:i=6; · subst i; rfl
    by_cases h7:i=7; · subst i; rfl
    by_cases h8:i=8; · subst i; rfl
    by_cases h9:i=9; · subst i; rfl
    by_cases h10:i=10; · subst i; rfl
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,if_false]
    rfl
  · rintro ⟨t,ht,tag,hTag,j,hj,r,hr,a,ha,h,hH,a',ha',h',hh',ht',hr',hO,hA,hB,hAddr,hPl⟩
    refine ⟨t,ht,tag,hTag,j,hj,r,hr,a,ha,h,hH,a',ha',h',hh',ht',hr',hO,hA,hB,hAddr,?_⟩
    have H:=(hh t tag j r a h a' h').mpr hPl
    convert H using 2
    funext i
    unfold subNEnv argEnv
    by_cases h0:i=0; · subst i; rfl
    by_cases h1:i=1; · subst i; rfl
    by_cases h2:i=2; · subst i; rfl
    by_cases h3:i=3; · subst i; rfl
    by_cases h4:i=4; · subst i; rfl
    by_cases h5:i=5; · subst i; rfl
    by_cases h6:i=6; · subst i; rfl
    by_cases h7:i=7; · subst i; rfl
    by_cases h8:i=8; · subst i; rfl
    by_cases h9:i=9; · subst i; rfl
    by_cases h10:i=10; · subst i; rfl
    simp only [h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,if_false]
    rfl

#print axioms spanSelector_exact
end ATG.PaperIPumpingInterval1076
