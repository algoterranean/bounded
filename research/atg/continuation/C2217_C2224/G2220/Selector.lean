namespace ATG.G2220
open ATG.G2212

-- The selected subfamily is a genuine relaxation of all actual guards.
def satisfies (x:List Bool) (rows:List (List Bool × Bool)):Prop :=
 ∀r∈rows,checkEq x r

theorem subset_satisfies (x:List Bool) (all sub:List (List Bool × Bool))
 (inc:∀r∈sub,r∈all) (h:satisfies x all):satisfies x sub :=
 fun r hr=>h r (inc r hr)

theorem forced_form (rows:List (List Bool × Bool)) (x a:List Bool) (b:Bool)
 (hs:satisfies x rows) (receipt:sumEq rows=(a,b)):bitDot a x=b := by
 have h:=sumEq_sound rows x hs
 rw[receipt] at h
 exact h

theorem forced_form_subset (all sub:List (List Bool × Bool)) (x a:List Bool) (b:Bool)
 (inc:∀r∈sub,r∈all) (hs:satisfies x all) (rec:sumEq sub=(a,b)):
 bitDot a x=b := forced_form sub x a b (subset_satisfies x all sub inc hs) rec

theorem forced_affine (rows:List (List Bool × Bool)) (x a:List Bool) (b c:Bool)
 (hs:satisfies x rows) (receipt:sumEq rows=(a,b)):
 Bool.xor (bitDot a x) c=Bool.xor b c := by
 rw[forced_form rows x a b hs receipt]

-- Specialization is exact on all actual witnesses of the branch, even though
-- the table itself is nonlinear.
theorem guard_specialize (obs:α→β) (f:β→γ) (defect:α→γ)
 (x:α) (b:β) (h:obs x=b) (guard:defect x=f (obs x)):defect x=f b := by
 rw[guard,h]

theorem selected_guards {α : Type} (all sub:List (α→Prop)) (x:α)
 (inc:∀g∈sub,g∈all) (sat:∀g∈all,g x):∀g∈sub,g x :=
 fun g hg=>sat g (inc g hg)

-- Any actual witness chooses precisely one observable branch. If receipt
-- construction covers each possible branch, there is no witness. No
-- requirement to enumerate the entire ambient root/defect assignment space.
theorem branch_receipt (sel:α→β) (base:α→Prop) (guards:α→Prop)
 (rows:β→List (List Bool×Bool)) (assignment:α→List Bool) (m:Nat)
 (sound:∀x,base x→guards x→satisfies (assignment x) (rows (sel x)))
 (cert:∀b,sumEq (rows b)=(List.replicate m false,true)):
 ¬ ∃x,base x ∧ guards x := by
 intro h
 obtain ⟨x,hb,hg⟩:=h
 exact contradiction_sound (rows (sel x)) m (assignment x) (cert (sel x)) (sound x hb hg)

-- Shared equality constraints make all repeated nonlinear control inputs
-- evaluate the same AND of the chosen selector bit with itself.
theorem shared_and (a b:Bool) (h:a=b): (a && b)=a := by
 subst b
 cases a <;> decide

theorem shifted_and_exclusion (a b e:Bool)
 (h1:e=(a && b)) (h2:e=Bool.xor (a && b) true):False := by
 have h := h1.symm.trans h2
 cases a <;> cases b <;> contradiction

#print axioms subset_satisfies
#print axioms forced_form
#print axioms forced_form_subset
#print axioms forced_affine
#print axioms guard_specialize
#print axioms selected_guards
#print axioms branch_receipt
#print axioms shared_and
#print axioms shifted_and_exclusion
end ATG.G2220
