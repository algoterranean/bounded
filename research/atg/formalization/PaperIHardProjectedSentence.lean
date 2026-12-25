import PaperIHardVirtualElimination

/-! Physical universal sentence has exactly E,Y,Z as its string
quantifiers. All metadata are bounded-number witnesses in its matrix. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
noncomputable section
set_option maxHeartbeats 1500000

def metadataBound (d : Nat) (a : NTerm) : NTerm :=
  match d with
  | 0=>.one
  | k+1=>.mul a (metadataBound k a)

def lowerMetadataBound (d : Nat) : NTerm :=
  metadataBound (d+2) (.add (.add (.add (.length 0) (.length 1)) (.length 2)) (.add .one .one))

def lowerPhysMap (i : Nat) : Nat := if i=0 then 2 else if i=1 then 0 else 1

def lowerClosure (d : Nat) (p : Formula) : FullFormula :=
  let B:=lowerMetadataBound d
  let body:=subBound (fun i=>.var (min i 5)) lowerPhysMap p
  .allS (.someS (.someS (.bounded (.someLE B (.someLE B (.someLE B (.someLE B (.someLE B (.someLE B body)))))))))

def LowerProjected (d : Nat) : FullFormula := lowerClosure d (lowerProjectedBody d)

def lowerBoundValue (M : Model) (d : Nat) (E Z Y : M.Str) :=
  evalTerm M (fun _=>M.zero) (fun i=>if i=0 then Z else if i=1 then Y else E) (lowerMetadataBound d)

theorem metadataBound_env (M : Model) (d : Nat) (n m : NEnv M) (s r : SEnv M)
    (a : NTerm) (h:evalTerm M n s a=evalTerm M m r a) :
    evalTerm M n s (metadataBound d a)=evalTerm M m r (metadataBound d a) := by
  induction d with
  | zero=>rfl
  | succ d ih=>simp [metadataBound,evalTerm,h,ih]

theorem lowerMetadataBound_env (M : Model) (d : Nat) (ν : NEnv M) (s : SEnv M) (E Z Y : M.Str) :
    evalTerm M ν (push Z (push Y (push E s))) (lowerMetadataBound d)=lowerBoundValue M d E Z Y := by
  unfold lowerMetadataBound lowerBoundValue
  apply metadataBound_env
  rfl

theorem lowerClosure_sem (M : Model) (d : Nat) (p : Formula) (ν : NEnv M) (s : SEnv M) :
    Holds M ν s (lowerClosure d p) ↔ ∀ E : M.Str,∃ Y Z : M.Str,∃ m l T n b q : M.Num,
      (M.le m (lowerBoundValue M d E Z Y) ∧ M.le l (lowerBoundValue M d E Z Y) ∧
       M.le T (lowerBoundValue M d E Z Y) ∧ M.le n (lowerBoundValue M d E Z Y) ∧
       M.le b (lowerBoundValue M d E Z Y) ∧ M.le q (lowerBoundValue M d E Z Y)) ∧
      Eval M (lowerNums M q b n T l m) (lowerPhysical M E Z Y) p := by
  unfold lowerClosure
  simp only [Holds,Eval,eval_subBound,lowerMetadataBound_env]
  have hn (q b n T l m : M.Num) (r : SEnv M) :
      subNEnv M (push q (push b (push n (push T (push l (push m ν)))))) r (fun i=>.var (min i 5))=lowerNums M q b n T l m := by
    funext i
    by_cases hi:i<5
    · interval_cases i <;> rfl
    · simp [subNEnv,lowerNums,evalTerm,push,Nat.min_eq_right (by omega : (5:Nat) ≤ i),
        show i≠0 by omega,show i≠1 by omega,show i≠2 by omega,show i≠3 by omega,show i≠4 by omega]
  have hs (E Z Y : M.Str) :
      subSEnv M (push Z (push Y (push E s))) lowerPhysMap=lowerPhysical M E Z Y := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [subSEnv,lowerPhysMap,lowerPhysical,push,h0,h1]
  simp only [hn,hs]
  constructor
  · intro h E
    obtain ⟨Y,Z,m,hm,l,hl,T,hT,n,hn,b,hb,q,hq,hp⟩:=h E
    exact ⟨Y,Z,m,l,T,n,b,q,⟨hm,hl,hT,hn,hb,hq⟩,hp⟩
  · intro h E
    obtain ⟨Y,Z,m,l,T,n,b,q,⟨hm,hl,hT,hn,hb,hq⟩,hp⟩:=h E
    exact ⟨Y,Z,m,hm,l,hl,T,hT,n,hn,b,hb,q,hq,hp⟩

theorem projected_implies_expanded (M : Model) (HV : Satisfies M V0.Axiom)
    (d : Nat) (ν : NEnv M) (s : SEnv M) :
    Holds M ν s (LowerProjected d)→Holds M ν s (LowerExpanded d) := by
  intro hp
  apply (LowerExpanded_sem M d ν s).mpr
  intro E
  obtain ⟨Y,Z,m,l,T,n,b,q,_,h⟩:=(lowerClosure_sem M d (lowerProjectedBody d) ν s).mp hp E
  obtain ⟨F,O,a,he⟩:=lowerProjected_expand M HV d (lowerNums M q b n T l m) E Z Y h
  exact ⟨a,Y,O,F,Z,m,l,T,n,b,q,he⟩

#print axioms metadataBound_env
#print axioms lowerMetadataBound_env
#print axioms lowerClosure_sem
#print axioms projected_implies_expanded
end
end PaperI.HardNative
