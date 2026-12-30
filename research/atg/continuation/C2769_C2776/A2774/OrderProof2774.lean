import PaperII
namespace ATG.PaperII.OrderProof2774

def leB (p q:Bool):Prop := p=true→q=true
def andCNF (u v z:Bool):Bool := (!z||u)&&(!z||v)&&(z|| !u|| !v)
def orCNF (u v z:Bool):Bool := (!u||z)&&(!v||z)&&(!z||u||v)
theorem and_exact (u v z:Bool):andCNF u v z=true↔ z=(u&&v):=by
  cases u <;> cases v <;> cases z <;> decide
theorem or_exact (u v z:Bool):orCNF u v z=true↔ z=(u||v):=by
  cases u <;> cases v <;> cases z <;> decide

theorem and_order (u v z u' v' z':Bool)
    (h₁:andCNF u v z=true)(h₂:andCNF u' v' z'=true)
    (hu:leB u u')(hv:leB v v'):leB z z':=by
  rw [and_exact] at h₁ h₂
  subst z; subst z'
  intro h
  simp only [Bool.and_eq_true] at h ⊢
  exact ⟨hu h.1,hv h.2⟩
theorem or_order (u v z u' v' z':Bool)
    (h₁:orCNF u v z=true)(h₂:orCNF u' v' z'=true)
    (hu:leB u u')(hv:leB v v'):leB z z':=by
  rw [or_exact] at h₁ h₂
  subst z; subst z'
  intro h
  simp only [Bool.or_eq_true] at h ⊢
  exact h.imp hu hv

/-- The actual historical literal valuation of positive/negative bit slots
coincides with the three ordinary gate clauses. -/
def andRows (u v z:Nat):CNF :=
  [[⟨z,false⟩,⟨u,true⟩],[⟨z,false⟩,⟨v,true⟩],[⟨z,true⟩,⟨u,false⟩,⟨v,false⟩]]
def orRows (u v z:Nat):CNF :=
  [[⟨u,false⟩,⟨z,true⟩],[⟨v,false⟩,⟨z,true⟩],[⟨z,false⟩,⟨u,true⟩,⟨v,true⟩]]

theorem and_raw (w:Word)(u v z:Nat)(a b c:Bool)
    (hu:w[u]?=some a)(hv:w[v]?=some b)(hz:w[z]?=some c):
    (andRows u v z).all (fun cl=>cl.any (litTrue w))=andCNF a b c:=by
  cases a <;> cases b <;> cases c <;> simp [andRows,andCNF,litTrue,hu,hv,hz]
theorem or_raw (w:Word)(u v z:Nat)(a b c:Bool)
    (hu:w[u]?=some a)(hv:w[v]?=some b)(hz:w[z]?=some c):
    (orRows u v z).all (fun cl=>cl.any (litTrue w))=orCNF a b c:=by
  cases a <;> cases b <;> cases c <;> simp [orRows,orCNF,litTrue,hu,hv,hz]

inductive MonoTree where
 | var (i:Nat)
 | and (l r:MonoTree)
 | or (l r:MonoTree)
def eval : MonoTree→(Nat→Bool)→Bool
 | .var i,x=>x i
 | .and a b,x=>eval a x && eval b x
 | .or a b,x=>eval a x || eval b x

theorem mono_eval (t:MonoTree)(x y:Nat→Bool)(h:∀ i,leB (x i) (y i)):
    leB (eval t x) (eval t y):=by
  induction t with
  | var i => exact h i
  | and a b ha hb=>
    exact and_order _ _ _ _ _ _ ((and_exact _ _ _).2 rfl) ((and_exact _ _ _).2 rfl) ha hb
  | or a b ha hb=>
    exact or_order _ _ _ _ _ _ ((or_exact _ _ _).2 rfl) ((or_exact _ _ _).2 rfl) ha hb

/-- Complement of a monotone conflict detector is one-sided
branch-propagating under the usual inclusion of assignment flags. -/
theorem accepted_child_parent (t:MonoTree)(x y:Nat→Bool)(h:∀ i,leB (x i) (y i))
    (hchild:eval t y=false):eval t x=false:=by
  cases hp:eval t x
  · rfl
  · have hbad:=mono_eval t x y h hp
    simp [hchild] at hbad

#print axioms and_exact
#print axioms or_exact
#print axioms and_order
#print axioms or_order
#print axioms and_raw
#print axioms or_raw
#print axioms mono_eval
#print axioms accepted_child_parent
end ATG.PaperII.OrderProof2774
