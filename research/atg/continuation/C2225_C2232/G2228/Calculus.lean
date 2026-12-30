import Std
namespace ATG.G2228
abbrev Mon := List Nat
abbrev Poly := List Mon
def evalMon (x:Nat→Bool) : Mon→Bool
 | []=>true
 | a::s=>x a && evalMon x s
def evalPoly (x:Nat→Bool) : Poly→Bool
 | []=>false
 | m::ps=>evalMon x m ^^ evalPoly x ps

theorem evalMon_append (x:Nat→Bool) (a b:Mon):
 evalMon x (a++b)= (evalMon x a && evalMon x b) := by
 induction a with
 | nil=>simp[evalMon]
 | cons u a ih=>simp[evalMon,ih,Bool.and_assoc]

theorem evalMon_repeat (x:Nat→Bool) (i:Nat) (a:Mon):
 evalMon x (i::i::a)=evalMon x (i::a) := by
 simp[evalMon]

theorem evalPoly_append (x:Nat→Bool)(a b:Poly):
 evalPoly x (a++b)= (evalPoly x a ^^ evalPoly x b) := by
 induction a with
 | nil=>simp[evalPoly]
 | cons u a ih=>simp[evalPoly,ih]

theorem evalPoly_cancelPair (x:Nat→Bool)(m:Mon)(p:Poly):
 evalPoly x (m::m::p)=evalPoly x p := by
 simp only[evalPoly]
 cases evalMon x m <;> cases evalPoly x p <;> rfl

def mulVar (i:Nat)(p:Poly):Poly := p.map (fun m=>i::m)
theorem evalPoly_mulVar (x:Nat→Bool)(i:Nat)(p:Poly):
 evalPoly x (mulVar i p)= (x i && evalPoly x p) := by
 induction p with
 | nil=>simp[evalPoly,mulVar]
 | cons a p ih=>
   change ((x i && evalMon x a) ^^ evalPoly x (mulVar i p)) =
     (x i && (evalMon x a ^^ evalPoly x p))
   rw[ih]
   cases x i <;> cases evalMon x a <;> cases evalPoly x p <;> rfl

-- A normalization step is admitted only with an exact semantic equality.
-- In the sparse implementation set union in monomials and XOR pair
-- cancellation produce such equalities. No unsigned/mod-one approximation.
inductive Derive (E:List Poly) : Poly→Prop where
 | input {p} : p∈E → Derive E p
 | add {p q} : Derive E p → Derive E q → Derive E (p++q)
 | mul {p} (i:Nat) : Derive E p → Derive E (mulVar i p)
 | norm {p q} : Derive E p → (∀ x,evalPoly x p=evalPoly x q) → Derive E q

theorem derivation_sound (E:List Poly)(p:Poly)(h:Derive E p)(x:Nat→Bool)
 (hx:∀q∈E,evalPoly x q=false):evalPoly x p=false := by
 induction h with
 | input hp => exact hx _ hp
 | add _ _ ihp ihq => rw[evalPoly_append,ihp,ihq];decide
 | mul i _ ih => simp[evalPoly_mulVar,ih]
 | norm _ he ih => rw[←he,ih]

theorem one_refutes (E:List Poly)(h:Derive E [[]]):
 ¬ ∃ x,∀q∈E,evalPoly x q=false := by
 intro he
 obtain ⟨x,hx⟩:=he
 have hn:=derivation_sound E [[]] h x hx
 change true=false at hn
 contradiction

-- Abstract completeness invariant for bounded-degree closure: if a set V
-- contains admissible generator rows and is closed under admissible
-- operations, every bounded derivation lies in V.
inductive BDeriv {P:Type} (E:P→Prop)(ok:P→Prop)(add:P→P→P)(mul:Nat→P→P):P→Prop where
 | input {p}:E p→ok p→BDeriv E ok add mul p
 | sum {p q}:BDeriv E ok add mul p→BDeriv E ok add mul q→ok (add p q)→BDeriv E ok add mul (add p q)
 | times {p}(i:Nat):BDeriv E ok add mul p→ok (mul i p)→BDeriv E ok add mul (mul i p)

theorem stable_closure_complete {P:Type}(E ok V:P→Prop)(add:P→P→P)(mul:Nat→P→P)
 (inputs:∀p,E p→ok p→V p)
 (sums:∀p q,V p→V q→ok (add p q)→V (add p q))
 (times:∀i p,V p→ok (mul i p)→V (mul i p))
 (p:P)(h:BDeriv E ok add mul p):V p := by
 induction h with
 | input hE hok=>exact inputs _ hE hok
 | sum _ _ hok hp hq=>exact sums _ _ hp hq hok
 | times i _ hok hp=>exact times i _ hp hok

-- The high-degree cancellation phenomenon in an exact Boolean ring:
-- multiplying the XOR of two rows by a bit equals XOR of their products.
theorem mul_cancel_distribute (x a b:Bool):
 (x && (a ^^ b))=((x && a) ^^ (x && b)) := by
 cases x <;> cases a <;> cases b <;> decide

-- Actual nonlinear-chain propagation, independent of the witness bits p_i.
def chainOK : List Bool→List Bool→Prop
 | t::u::ts,p::ps => u=(t && p) ∧ chainOK (u::ts) ps
 | _,_ => True
theorem chain_zero_step (a b p:Bool)(ha:a=false)(h:b=(a && p)):b=false := by
 rw[ha] at h
 exact h

#print axioms evalMon_append
#print axioms evalMon_repeat
#print axioms evalPoly_append
#print axioms evalPoly_cancelPair
#print axioms evalPoly_mulVar
#print axioms derivation_sound
#print axioms one_refutes
#print axioms stable_closure_complete
#print axioms mul_cancel_distribute
#print axioms chain_zero_step
end ATG.G2228
