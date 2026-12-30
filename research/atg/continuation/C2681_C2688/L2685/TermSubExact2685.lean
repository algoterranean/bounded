import CanonicalExact2685
import Narrow2645
namespace ATG.PAResearch.L2685
open PNP.Meta.PA
open ATG.PAResearch.L2517
set_option maxHeartbeats 3000000

variable {α:Type}

def substTermNum (s:α→Nat→PATerm) (a:α) (n:Nat):Option Nat:=
  (decodeTerm n).map (fun t=>gnumTerm (substT (s a) t))

def termSubStep (s:α→Nat→PATerm) (a:α) (n:Nat) (r:List (Option Nat)):Option Nat:=
  if n%5=0 then some (gnumTerm (s a (n/5)))
  else if n%5=1 then if n/5=0 then some 1 else none
  else if n%5=2 then (lookup r (n/5)).map (tagU 2)
  else if n%5=3 then branch2 3 r (n/5)
  else if n%5=4 then branch2 4 r (n/5)
  else none


theorem termSubStep_exact (s:α→Nat→PATerm) (a:α) (n:Nat):
    termSubStep s a n ((List.range n).map (substTermNum s a))=substTermNum s a n:=by
  cases n with
  | zero=>simp [termSubStep,substTermNum,decodeTerm,substT]
  | succ n=>
    have hd:(n+1)/5<n+1:=Nat.div_lt_self (by omega) (by decide)
    rw [termSubStep]
    unfold substTermNum
    rw [decodeTerm]
    split
    · rfl
    · rename_i h
      split
      · rename_i h'
        split <;> rename_i hv <;> simp [hv,substT,gnumTerm]
      · rename_i h'
        split
        · rename_i h''
          rw [lookup_range _ hd]
          cases decodeTerm ((n+1)/5) <;> rfl
        · rename_i h''
          split
          · rename_i h3
            rw [branch2_range _ _ _ _ (Nat.le_of_lt hd)]
            split
            · rename_i a b hu
              simp only [hu,Option.bind_some]
              unfold map2
              cases decodeTerm a <;> cases decodeTerm b <;> rfl
            · rename_i hu
              simp [hu]
          · rename_i h3
            split
            · rename_i h4
              rw [branch2_range _ _ _ _ (Nat.le_of_lt hd)]
              split
              · rename_i a b hu
                simp only [hu,Option.bind_some]
                unfold map2
                cases decodeTerm a <;> cases decodeTerm b <;> rfl
              · rename_i hu
                simp [hu]
            · rfl



#print axioms termSubStep_exact
end ATG.PAResearch.L2685
