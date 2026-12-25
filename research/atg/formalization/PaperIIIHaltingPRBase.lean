import PaperIIICantorJoinedOracle
import PaperIIIV0Mod
import StandardV0

set_option linter.unusedVariables false
namespace ATG.PaperIIIHalting
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.StandardV0 ATGPaperIIIV0Arith ATGPaperIIIV0Mod ATGPaperIIIModEntail
open PaperI.NativeFormula
noncomputable section

/-- Actual graph formula representation: true standard graph pairs hold in
EVERY model of bare V0 (finite standard witnesses); in the standard model
the formula holds only for the genuine graph. No totality in weak models
and no truth predicate are assumed. -/
def Represents (f:Nat→Nat) (P:FullFormula) : Prop :=
  (∀ (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M) (a:Nat),
    n 0=nv M a→n 1=nv M (f a)→Holds M n s P) ∧
  (∀ (n:NEnv stdCanonical) (s:SEnv stdCanonical),Holds stdCanonical n s P ↔ n 1=f (n 0))

def GraphApp (P:FullFormula) (x y:NTerm) : FullFormula :=
  subst (fun i=>if i=0 then x else if i=1 then y else .zero) id P

theorem app_true {f:Nat→Nat} {P:FullFormula} (H:Represents f P)
    (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M) (a:Nat) (x y:NTerm)
    (hx:evalTerm M n s x=nv M a) (hy:evalTerm M n s y=nv M (f a)) :
    Holds M n s (GraphApp P x y) := by
  rw [GraphApp,holds_subst]
  exact H.1 M HV _ _ a (by simpa [subNEnv] using hx) (by simpa [subNEnv] using hy)

theorem app_std {f:Nat→Nat} {P:FullFormula} (H:Represents f P)
    (n:NEnv stdCanonical) (s:SEnv stdCanonical) (x y:NTerm) :
    Holds stdCanonical n s (GraphApp P x y) ↔ evalTerm stdCanonical n s y=f (evalTerm stdCanonical n s x) := by
  rw [GraphApp,holds_subst,H.2]
  simp [subNEnv]

def PairFormula (a b c:NTerm) : FullFormula :=
  .bounded (.or (.and (V0.lt a b) (.eq c (.add (.mul b b) a)))
    (.and (.not (V0.lt a b)) (.eq c (.add (.add (.mul a a) a) b))))

theorem pair_true (M:Model.{0,0}) (HV:Satisfies M V0.Axiom) (n:NEnv M) (s:SEnv M)
    (a b c:NTerm) (x y:Nat) (ha:evalTerm M n s a=nv M x)
    (hb:evalTerm M n s b=nv M y) (hc:evalTerm M n s c=nv M (Nat.pair x y)) :
    Holds M n s (PairFormula a b c) := by
  have F:=basic_facts M HV s
  simp only [PairFormula,Holds,Eval,V0.eval_lt,evalTerm,ha,hb,hc]
  rw [nv_mul F,nv_add F,nv_mul F,nv_add F,nv_add F]
  by_cases h:x<y
  · exact Or.inl ⟨(numeral_lt F x y).mpr h,by simp [Nat.pair,h]⟩
  · exact Or.inr ⟨fun hh=>h ((numeral_lt F x y).mp hh),by simp [Nat.pair,h]⟩

theorem pair_std (n:NEnv stdCanonical) (s:SEnv stdCanonical) (a b c:NTerm) :
    Holds stdCanonical n s (PairFormula a b c) ↔ evalTerm stdCanonical n s c=
      Nat.pair (evalTerm stdCanonical n s a) (evalTerm stdCanonical n s b) := by
  let x:Nat:=evalTerm stdCanonical n s a
  let y:Nat:=evalTerm stdCanonical n s b
  let z:Nat:=evalTerm stdCanonical n s c
  change ((x≤y ∧ x≠y) ∧ z=y*y+x) ∨ (¬(x≤y ∧ x≠y) ∧ z=x*x+x+y) ↔ z=Nat.pair x y
  rw [← Nat.lt_iff_le_and_ne]
  by_cases h:x<y <;> simp [Nat.pair,h]

theorem repr_zero : Represents (fun _=>0) (.bounded (.eq (.var 1) .zero)) := by
  constructor
  · intro M HV n s a ha hb
    exact hb
  · intro n s
    rfl

theorem repr_succ : Represents Nat.succ (.bounded (.eq (.var 1) (.add (.var 0) .one))) := by
  constructor
  · intro M HV n s a ha hb
    change n 1=M.add (n 0) M.one
    rw [hb,ha]
    rfl
  · intro n s
    rfl

def LeftFormula : FullFormula := .someN (PairFormula (.var 2) (.var 0) (.var 1))
def RightFormula : FullFormula := .someN (PairFormula (.var 0) (.var 2) (.var 1))

theorem repr_left : Represents (fun x=>x.unpair.1) LeftFormula := by
  constructor
  · intro M HV n s a ha hb
    refine ⟨nv M a.unpair.2,?_⟩
    apply pair_true M HV _ s _ _ _ a.unpair.1 a.unpair.2
    · exact hb
    · rfl
    · simpa only [Nat.pair_unpair] using ha
  · intro n s
    change (∃ x:Nat,Holds stdCanonical (push x n) s _) ↔ _
    simp only [pair_std,evalTerm,push]
    constructor
    · rintro ⟨x,h⟩
      rw [h,Nat.unpair_pair]
    · intro h
      exact ⟨(n 0).unpair.2,by rw [h,Nat.pair_unpair]⟩

theorem repr_right : Represents (fun x=>x.unpair.2) RightFormula := by
  constructor
  · intro M HV n s a ha hb
    refine ⟨nv M a.unpair.1,?_⟩
    apply pair_true M HV _ s _ _ _ a.unpair.1 a.unpair.2
    · rfl
    · exact hb
    · simpa only [Nat.pair_unpair] using ha
  · intro n s
    change (∃ x:Nat,Holds stdCanonical (push x n) s _) ↔ _
    simp only [pair_std,evalTerm,push]
    constructor
    · rintro ⟨x,h⟩
      rw [h,Nat.unpair_pair]
    · intro h
      exact ⟨(n 0).unpair.1,by rw [h,Nat.pair_unpair]⟩

def PairOf (P Q:FullFormula) : FullFormula :=
  .someN (.someN (.and (GraphApp P (.var 2) (.var 1))
    (.and (GraphApp Q (.var 2) (.var 0)) (PairFormula (.var 1) (.var 0) (.var 3)))))
def CompOf (P Q:FullFormula) : FullFormula :=
  .someN (.and (GraphApp Q (.var 1) (.var 0)) (GraphApp P (.var 0) (.var 2)))

theorem repr_pair {f g:Nat→Nat} {P Q:FullFormula} (hf:Represents f P) (hg:Represents g Q) :
    Represents (fun x=>Nat.pair (f x) (g x)) (PairOf P Q) := by
  constructor
  · intro M HV n s a ha hb
    refine ⟨nv M (f a),nv M (g a),?_,?_,?_⟩
    · exact app_true hf M HV _ s a _ _ ha rfl
    · exact app_true hg M HV _ s a _ _ ha rfl
    · exact pair_true M HV _ s _ _ _ (f a) (g a) rfl rfl hb
  · intro n s
    change (∃ a b:Nat,Holds stdCanonical (push b (push a n)) s
      (GraphApp P (.var 2) (.var 1)) ∧ Holds stdCanonical (push b (push a n)) s
      (GraphApp Q (.var 2) (.var 0)) ∧ Holds stdCanonical (push b (push a n)) s
      (PairFormula (.var 1) (.var 0) (.var 3))) ↔ _
    simp only [app_std hf,app_std hg,pair_std,evalTerm,push]
    constructor
    · rintro ⟨a,b,rfl,rfl,h⟩; exact h
    · intro h;exact ⟨_,_,rfl,rfl,h⟩

theorem repr_comp {f g:Nat→Nat} {P Q:FullFormula} (hf:Represents f P) (hg:Represents g Q) :
    Represents (fun x=>f (g x)) (CompOf P Q) := by
  constructor
  · intro M HV n s a ha hb
    exact ⟨nv M (g a),app_true hg M HV _ s a _ _ ha rfl,
      app_true hf M HV _ s (g a) _ _ rfl hb⟩
  · intro n s
    change (∃ a:Nat,Holds stdCanonical (push a n) s (GraphApp Q (.var 1) (.var 0)) ∧
      Holds stdCanonical (push a n) s (GraphApp P (.var 0) (.var 2))) ↔ _
    simp only [app_std hf,app_std hg,evalTerm,push]
    constructor
    · rintro ⟨a,rfl,h⟩;exact h
    · intro h;exact ⟨_,rfl,h⟩

end
end ATG.PaperIIIHalting

#print axioms ATG.PaperIIIHalting.app_true
#print axioms ATG.PaperIIIHalting.app_std
#print axioms ATG.PaperIIIHalting.pair_true
#print axioms ATG.PaperIIIHalting.pair_std
#print axioms ATG.PaperIIIHalting.repr_zero
#print axioms ATG.PaperIIIHalting.repr_succ
#print axioms ATG.PaperIIIHalting.repr_left
#print axioms ATG.PaperIIIHalting.repr_right
#print axioms ATG.PaperIIIHalting.repr_pair
#print axioms ATG.PaperIIIHalting.repr_comp
