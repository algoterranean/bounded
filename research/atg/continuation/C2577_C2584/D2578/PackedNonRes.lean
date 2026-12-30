import FormedExtension
namespace D2578
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVCompare D2562
noncomputable section
open Classical
set_option maxHeartbeats 2000000

-- Fixed four-field weakening row: clause, previous index, unused,
-- actual current variable bound. Tautology: clause, unused, unused,
-- current bound. An external checked tag dispatch selects the rule.
def packedWeak : Code 4:=.compose
  (mul (leT (.var 0) (len (.var 3)))
    (mul (leT (succ rowI) (.var 0))
      (mul (.app weakCode ![rowL,rowClause]) (.app rangeCode ![rowClause,rowPivot]))))
def packedTaut : Code 4:=.compose
  (mul (leT (.var 0) (len (.var 3)))
    (mul (.app tautCode (fun _=>rowClause)) (.app rangeCode ![rowClause,rowPivot])))

theorem packedWeak_exact (i q r s:Nat):
  evalCode packedWeak ![i,q,r,s]=1 ↔
    i≤s.size ∧ digitOf s r 1 < i ∧
    evalCode weakCode ![digitOf s (G2420.digit (2^(4*s.size)) q (digitOf s r 1)) 0,digitOf s r 0]=1 ∧
    evalCode rangeCode ![digitOf s r 0,digitOf s r 3]=1:=by
  let e:Args 4:=![i,q,r,s]
  have hi:evalTerm rowI e=digitOf s r 1:=field_exact _ _ _ _
  have hc:evalTerm rowClause e=digitOf s r 0:=field_exact _ _ _ _
  have hp:evalTerm rowPivot e=digitOf s r 3:=field_exact _ _ _ _
  change evalTerm (leT (.var 0) (len (.var 3))) e *
    (evalTerm (leT (succ rowI) (.var 0)) e *
     (evalCode weakCode (fun j=>evalTerm (![rowL,rowClause] j) e)*
      evalCode rangeCode (fun j=>evalTerm (![rowClause,rowPivot] j) e)))=1 ↔ _
  rw [leT_eval,leT_eval,eval_vec2,eval_vec2,hc,hp]
  change (if i ≤ s.size then 1 else 0)*
    ((if evalTerm rowI e + 1 ≤ i then 1 else 0)*
      (evalCode weakCode ![evalTerm rowL e,digitOf s r 0]*
        evalCode rangeCode ![digitOf s r 0,digitOf s r 3]))=1 ↔ _
  rw [hi]
  by_cases h1:i≤s.size <;> by_cases h2:digitOf s r 1 < i
  all_goals try simp [h1,h2,Nat.succ_le_iff]
  have hl:evalTerm rowL e=digitOf s (G2420.digit (2^(4*s.size)) q (digitOf s r 1)) 0:=by
    rw [rowL,parent_exact]
    · rw [hi];rfl
    · rw [hi];change digitOf s r 1≤s.size;omega
  rw [hl]
  simp

theorem packedTaut_exact (i q r s:Nat):
  evalCode packedTaut ![i,q,r,s]=1 ↔
    i≤s.size ∧ evalCode tautCode (fun _=>digitOf s r 0)=1 ∧
    evalCode rangeCode ![digitOf s r 0,digitOf s r 3]=1:=by
  let e:Args 4:=![i,q,r,s]
  have hc:evalTerm rowClause e=digitOf s r 0:=field_exact _ _ _ _
  have hp:evalTerm rowPivot e=digitOf s r 3:=field_exact _ _ _ _
  change evalTerm (leT (.var 0) (len (.var 3))) e*
    (evalCode tautCode (fun _=>evalTerm rowClause e)*
      evalCode rangeCode (fun j=>evalTerm (![rowClause,rowPivot] j) e))=1 ↔ _
  rw [leT_eval,eval_vec2,hc,hp]
  change (if i ≤ s.size then 1 else 0)*
    (evalCode tautCode (fun _=>digitOf s r 0)*
      evalCode rangeCode ![digitOf s r 0,digitOf s r 3])=1 ↔ _
  by_cases h1:i≤s.size
  · simp [h1]
  · simp [h1]

#print axioms packedWeak_exact
#print axioms packedTaut_exact
end
end D2578
