import CanonicalNext
namespace D2618
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCompare
open ATG.BinaryPVSelect ATG.BinaryPVIteration D2554.Formed D2562 D2578 D2586 D2602 D2610
noncomputable section
set_option maxHeartbeats 3000000

-- Extract the four short metadata fields from an actual previous
-- accepted stateful row. This is a single formed FP function.
def innerBase {n:Nat}(s:Term n):Term n:=sh (frameT s) one
def packInner {n:Nat}(s:Term n):List (Term n)→Term n
  | []=>z
  | t::ts=>add t (mul (innerBase s) (packInner s ts))

theorem innerBase_exact {n:Nat}(s:Term n)(e:Args n):
    evalTerm (innerBase s) e=B (evalTerm s e):=by
  change 2^((evalTerm (frameT s) e).size*Nat.size 1)=_
  rw [frame_exact,Nat.size_one,Nat.mul_one]
  rfl

theorem packInner_exact {n:Nat}(s:Term n)(ts:List (Term n))(e:Args n):
    evalTerm (packInner s ts) e=D2570.pack (B (evalTerm s e)) (ts.map (fun t=>evalTerm t e)):=by
  induction ts with
  | nil=>rfl
  | cons a ts ih=>
    change evalTerm a e+evalTerm (innerBase s) e*evalTerm (packInner s ts) e=_
    rw [ih,innerBase_exact];rfl

def projectionTerm : Term 3:=chooseT (eqT (.var 0) z) z
  (packInner (.var 2)
    [fieldS (.var 2) (.var 1) three,
      fieldS (.var 2) (.var 1) four,
      fieldS (.var 2) (.var 1) five,
      fieldS (.var 2) (.var 1) six])
def projectionCode : Code 3:=.compose projectionTerm

theorem projection_exact (i r s:Nat):
    evalCode projectionCode ![i,r,s]=if i=0 then 0 else projectInstr s r:=by
  change evalTerm projectionTerm ![i,r,s]=_
  rw [projectionTerm,chooseT_eval,eqT_eval]
  change (if (if i=0 then 1 else 0)=0 then _ else 0)=_
  rw [packInner_exact]
  simp only [List.map_cons,List.map_nil,fieldS_exact]
  by_cases h:i=0 <;>simp [h] <;> rfl

-- This bound holds for all raw strings, without parsing them or
-- assuming the paid raw length/legality. At i=0 the checker itself
-- enforces the literal formed initializer; at i>0 its own guards
-- give the index bound and the canonical successor theorem applies.
theorem source_open_normalization (i q r s raw:Nat)
    (H:evalCode sourceStep ![i,q,r,s,raw]=1):
    let u:=evalCode projectionCode ![i,r,s]
    u < (B s)^4 ∧ r < outerBase s ∧ evalCode genRow ![i,q,u,s,raw]=r:=by
  let init:=evalCode initialRowCode ![raw,s]
  have he:evalCode sourceStep ![i,q,r,s,raw]=evalCode initializedStep ![i,q,r,s,init]:=by
    change evalCode initializedStep (fun j=>evalTerm (![.var 0,.var 1,.var 2,.var 3,
      .app initialRowCode ![.var 4,.var 3]] j) ![i,q,r,s,raw])=_
    rw [eval5]
    have hinit:evalTerm (.app initialRowCode ![.var 4,.var 3]) ![i,q,r,s,raw]=init:=by
      change evalCode initialRowCode (fun j=>evalTerm (![.var 4,.var 3] j) ![i,q,r,s,raw])=_
      rw [eval_vec2]
      rfl
    rw [hinit]
    rfl
  rw [he,initializedStep_exact] at H
  dsimp only
  rw [projection_exact]
  by_cases hi:i=0
  · rw [if_pos hi] at H ⊢
    exact ⟨Nat.pow_pos (Nat.two_pow_pos _),H.2,by
      rw [genRow_exact _ _ _ _ _ (by omega),if_pos hi]
      exact H.1.symm⟩
  · rw [if_neg hi] at H ⊢
    have hstep : 1 ≤ i ∧ i ≤ s.size ∧ r < outerBase s := by
      obtain ⟨a,b,c,_⟩:=(stepCode_exact _ _ _ _).mp H
      exact ⟨a,b,c⟩
    obtain ⟨hu,hgen⟩:=accepted_step_generated i q r s H
    exact ⟨hu,hstep.2.2,by rw [genRow_exact _ _ _ _ _ hstep.2.1,if_neg hi];exact hgen⟩

#print axioms projection_exact
#print axioms source_open_normalization
end
end D2618
