import Std
namespace ATG.BatchMax3251

inductive LexGreater : List Nat→List Nat→Prop
  | head {a b:Nat}(ha:b<a)(xs ys:List Nat) : LexGreater (a::xs) (b::ys)
  | tail {xs ys:List Nat}(a:Nat) : LexGreater xs ys→LexGreater (a::xs) (a::ys)

theorem repair_prefix (pre postOld postNew:List Nat)(old fresh:Nat)
    (h:old<fresh) :
    LexGreater (pre++fresh::postNew) (pre++old::postOld) := by
  induction pre with
  | nil => exact LexGreater.head h _ _
  | cons x xs ih => exact LexGreater.tail x ih

/-- A global lex maximum cannot contain a batch for which a false
negative can be appended on the SAME earlier branch, followed by a
valid new suffix. No requirement to preserve the old later masks. -/
theorem max_no_repair {T:Type}(valid:T→Prop)(counts:T→List Nat)
    (t:T)(pre oldSuffix:List Nat)(old:Nat)
    (ht:counts t = pre++old::oldSuffix)
    (hmax:∀ u,valid u→¬LexGreater (counts u) (counts t))
    (repair:∃ u fresh newSuffix,valid u∧old<fresh∧counts u=pre++fresh::newSuffix) :
    False := by
  obtain ⟨u,fresh,newSuffix,hu,hgt,heq⟩:=repair
  apply hmax u hu
  rw [heq,ht]
  exact repair_prefix pre oldSuffix newSuffix old fresh hgt

/-- If the actual common batch truth has any omitted YES, a count
of marked positives is strictly improvable by appending it. -/
def ones : List Bool→Nat
  | [] => 0
  | b::bs => (if b then 1 else 0)+ones bs

theorem add_missing (pre post:List Bool) :
    ones (pre++false::post)<ones (pre++true::post) := by
  induction pre with
  | nil => simp [ones]
  | cons b bs ih =>
    simp only [List.cons_append,ones]
    omega

#print axioms repair_prefix
#print axioms max_no_repair
#print axioms add_missing
end ATG.BatchMax3251
