import Init
namespace Z1428

def Pass (yes valid supplied : Bool) : Prop := if yes then supplied = true else valid = false

theorem transported_old_yes (valid supplied : Bool) (h : supplied = true) :
    Pass true valid supplied := by simp [Pass,h]

theorem cached_no_pass (valid : Bool) : Pass false valid false ↔ valid = false := by
  simp [Pass]

theorem only_cached_no_obstruction (valid : Bool) :
    ¬ Pass false valid false ↔ valid = true := by cases valid <;> simp [Pass]

theorem positive_table_excludes_upgrade (member : Bool) (h : member = true)
    (yes : Bool) (rule : member = true → yes = true) : yes = true := rule h

theorem repair_new (member recognized candidate yes : Bool)
    (hpos : member = true → yes = true)
    (hneg : recognized = true → candidate = false)
    (hyes : yes = false) (hv : candidate = true) :
    member = false ∧ recognized = false := by
  cases member <;> cases recognized <;> simp_all

theorem cache_monotone (xs : List Nat) (n : Nat) :
    n ∈ n::xs ∧ ∀ k, k ∈ xs → k ∈ n::xs := by
  simp only [List.mem_cons,true_or,true_and]
  exact fun k h => Or.inr h

#print axioms transported_old_yes
#print axioms cached_no_pass
#print axioms only_cached_no_obstruction
#print axioms positive_table_excludes_upgrade
#print axioms repair_new
#print axioms cache_monotone
end Z1428
