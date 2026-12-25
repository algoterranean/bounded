import BinaryPVSharpSearch1071

/-! A genuine formed binary witness for a failing halving edge. The
recursion follows the actual binary notation of the alleged failed value;
no search over integers below that numeric value is performed. -/
set_option maxHeartbeats 1000000
set_option maxRecDepth 10000
namespace ATG.BinaryPVHalvingWitness1071
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVIteration
noncomputable section

def current {n:Nat}(odd:Bool):Term (n+2):=
  if odd then succ (mul two (.var 1)) else mul two (.var 1)
def step {n:Nat}(p:Code (n+1))(odd:Bool):Code (n+2):=
  .compose (chooseT (.app p (fun j=>.var j.succ)) (current odd) (.var 0))
def witness {n:Nat}(p:Code (n+1)):Code (n+1):=
  .notation (.compose z) (step p false) (step p true) (.compose (.var 0))

theorem step_exact {n:Nat}(p:Code (n+1))(odd:Bool)(w u:Nat)(x:Args n):
    evalCode (step p odd) (push w (push u x))=
      if evalCode p (push u x)=0 then w else 2*u+(if odd then 1 else 0):=by
  change evalCode chooseCode (fun j=>evalTerm (![.app p (fun j=>.var j.succ),current odd,.var 0] j)
    (push w (push u x)))=_
  rw [eval_vec3,choose_exact]
  have he:evalTerm (.app p (fun j=>.var j.succ)) (push w (push u x))=evalCode p (push u x):=rfl
  rw [he]
  cases odd <;> rfl

theorem witness_bound {n:Nat}(p:Code (n+1))(x:Args n)(y:Nat):
    evalCode (witness p) (push y x)≤y:=by
  exact notation_bound (.compose z) (step p false) (step p true) (.compose (.var 0)) _

theorem witness_zero {n:Nat}(p:Code (n+1))(x:Args n):
    evalCode (witness p) (push 0 x)=0:=by
  have h:=witness_bound p x 0
  omega

theorem witness_succ {n:Nat}(p:Code (n+1))(x:Args n)(u:Nat)(odd:Bool)
    (hy:0<2*u+(if odd then 1 else 0)):
    evalCode (witness p) (push (2*u+(if odd then 1 else 0)) x)=
      if evalCode p (push u x)=0 then evalCode (witness p) (push u x)
      else 2*u+(if odd then 1 else 0):=by
  let w:=evalCode (witness p) (push u x)
  have hW:w≤u:=witness_bound p x u
  have hstep:evalCode (step p odd) (push w (push u x))≤2*u+(if odd then 1 else 0):=by
    rw [step_exact]
    split <;> omega
  unfold witness
  change recValue _ _ _ _ (tail (push (2*u+(if odd then 1 else 0)) x)) (2*u+(if odd then 1 else 0))=_
  rw [push_tail]
  have hw:recValue (evalCode (.compose z)) (evalCode (step p false)) (evalCode (step p true))
      (evalCode (.compose (.var 0))) x u=w:=by
    simp only [w,witness,evalCode,push_tail,push_zero]
  cases odd with
  | false=>
    simp only [Bool.false_eq_true,if_false,Nat.add_zero] at hy hstep ⊢
    have hU:u≠0:=by omega
    rw [recValue_even _ _ _ _ _ u hU (by change _≤2*u;rw [hw];exact hstep),hw,step_exact]
    rfl
  | true=>
    simp only [if_true] at hstep ⊢
    rw [recValue_odd _ _ _ _ _ u (by change _≤2*u+1;rw [hw];exact hstep),hw,step_exact]
    rfl

theorem witness_spec {n:Nat}(p:Code (n+1))(x:Args n)(h0:evalCode p (push 0 x)≠0)
    (y:Nat)(hy:evalCode p (push y x)=0):
    let w:=evalCode (witness p) (push y x)
    w≤y ∧ evalCode p (push w x)=0 ∧ evalCode p (push (w/2) x)≠0:=by
  induction y using Nat.strong_induction_on with
  | h y ih=>
    have hpos:0<y:=Nat.pos_of_ne_zero (fun h=>h0 (h ▸ hy))
    let u:=y/2
    let odd:Bool:=decide (y%2=1)
    have he:y=2*u+(if odd then 1 else 0):=by
      dsimp [u,odd]
      rcases Nat.mod_two_eq_zero_or_one y with h|h <;> simp [h] <;> omega
    have hw:=witness_succ p x u odd (by omega)
    rw [←he] at hw
    have hu:u<y:=by dsimp [u];omega
    dsimp only
    by_cases hp:evalCode p (push u x)=0
    · rw [hw,if_pos hp]
      obtain ⟨hW,hBad,hParent⟩:=ih u hu hp
      exact ⟨by omega,hBad,hParent⟩
    · rw [hw,if_neg hp]
      exact ⟨le_rfl,hy,hp⟩

#print axioms step_exact
#print axioms witness_bound
#print axioms witness_zero
#print axioms witness_succ
#print axioms witness_spec
end
end ATG.BinaryPVHalvingWitness1071
