import Std
namespace ATG.BatchRepair3275
variable {Q W:Type}
structure Row (Q W:Type) where
  raw:Q
  yes:Bool
  witness:W

def valid (Val:Q→W→Prop)(row:Row Q W) : Prop :=
  row.yes=true→Val row.raw row.witness

def batchValid (Val:Q→W→Prop)(rows:List (Row Q W)) : Prop :=
  ∀ r∈rows,valid Val r

def count : List (Row Q W)→Nat
  | [] => 0
  | r::rs => (if r.yes then 1 else 0)+count rs

theorem repair_count (pre post:List (Row Q W))(q:Q)(old fresh:W) :
    count (pre++⟨q,true,fresh⟩::post) =
    count (pre++⟨q,false,old⟩::post)+1 := by
  induction pre with
  | nil => simp [count];omega
  | cons a as ih =>
    simp only [List.cons_append,count,ih]
    omega

/-- Repair one false NO in a nonadaptive batch; ALL other actual
YES witness rows retained, and raw batch query list unchanged. -/
theorem repair_valid (Val:Q→W→Prop)(pre post:List (Row Q W))
    (q:Q)(old fresh:W)
    (h:batchValid Val (pre++⟨q,false,old⟩::post))
    (hf:Val q fresh) :
    batchValid Val (pre++⟨q,true,fresh⟩::post) := by
  intro r hr
  rcases List.mem_append.mp hr with hp|hs
  · exact h r (List.mem_append_left _ hp)
  · rcases List.mem_cons.mp hs with he|hh
    · rw [he];exact fun _=>hf
    · exact h r (List.mem_append_right _ (List.mem_cons_of_mem _ hh))

theorem repair_raws (pre post:List (Row Q W))(q:Q)(old fresh:W) :
    (pre++⟨q,true,fresh⟩::post).map Row.raw =
    (pre++⟨q,false,old⟩::post).map Row.raw := by
  simp

#print axioms repair_count
#print axioms repair_valid
#print axioms repair_raws
end ATG.BatchRepair3275
