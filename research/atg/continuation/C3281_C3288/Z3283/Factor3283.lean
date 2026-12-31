import Std
namespace ATG.Factor3283

variable {S R:Type}

-- Local blocks already have their exact internal transcript via
-- a frozen count-profile roster for their boundary state.
def macroRun (table:Nat→S→S×List R) : Nat→Nat→S→List R
  | 0,_,_ => []
  | k+1,i,s => (table i s).2 ++ macroRun table k (i+1) (table i s).1

theorem macro_correct (table:Nat→S→S×List R)(ok:Nat→S→Prop)(exactRow:R→Prop)
    (hnext:∀ i s,ok i s→ok (i+1) (table i s).1)
    (hlocal:∀ i s,ok i s→∀ r,r∈(table i s).2→exactRow r)
    (k i:Nat)(s:S)(hs:ok i s) :
    ∀ r,r∈macroRun table k i s→exactRow r := by
  induction k generalizing i s with
  | zero => simp [macroRun]
  | succ k ih =>
    intro r hr
    rcases List.mem_append.mp hr with h|h
    · exact hlocal i s hs r h
    · exact ih (i+1) (table i s).1 (hnext i s hs) r h

-- Explicit numerical roster budget: summing local profile products
-- across boundary state cells, not multiplying over independent blocks.
def rosterSize : List (Nat×Nat)→Nat
  | [] => 0
  | (states,profiles)::xs => states*profiles+rosterSize xs

theorem sum_budget (xs:List (Nat×Nat))(s p:Nat)
    (hb:∀ a∈xs,a.1≤s∧a.2≤p) :
    rosterSize xs≤xs.length*s*p := by
  induction xs with
  | nil => simp [rosterSize]
  | cons a xs ih =>
    obtain ⟨u,v⟩:=a
    have ha:=hb (u,v) (by simp)
    have hi:=ih (fun z hz=>hb z (List.mem_cons_of_mem _ hz))
    have hmul:u*v≤s*p:=Nat.mul_le_mul ha.1 ha.2
    simp only [rosterSize,List.length_cons,Nat.succ_mul,Nat.add_mul]
    omega

#print axioms macro_correct
#print axioms sum_budget
end ATG.Factor3283
