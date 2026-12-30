import Std
namespace ATG.G2284

-- Explicit prefix trie allocates initial state, empty prefix and one
-- distinct prefix per data bit. Full packet has a q+2 one-hot field.
theorem no_fit_expanded_history (q hist n : Nat)
 (stateField:q+2≤hist) (newLong:hist≤n)
 (fit:n+2≤q) : False := by omega

theorem no_fit_header_q (q clauses n : Nat)
 (many:q+1≤clauses) (literal:clauses≤n) (fit:n+2≤q) : False := by omega

theorem enough_slots (q reserved prefixSum nKeys : Nat)
 (room:2+reserved+prefixSum≤q) (actual:nKeys≤prefixSum) :
 2+reserved+nKeys≤q := by omega

-- Aggregate linear feedback budget, e.g. sum of all new literal
-- prefixes bounded by floor(q/2)+externalBound.
theorem half_feedback (B q nKeys reserved : Nat)
 (cap:nKeys≤q/2+B) (room:2*(B+reserved+2)≤q) :
 2+reserved+nKeys≤q := by omega

-- Finite one-key code-inspection selection: select opposite of which
-- of two keys already positive; the selected key is never supported
-- by exactly this one-key plan.
theorem alternate (b:Bool): !(!b)=b := by cases b <;> rfl
theorem no_singleton_fixed (b:Bool): !b ≠ b := by cases b <;> decide

-- Abstract row-table transport: if every actual used row of a finite
-- trajectory agrees in the new table, exact state sequence is retained.
def replay {α ι:Type} (step : α→ι→α) (s:α) : List ι→List α
| [] => [s]
| i::is => s::replay step (step s i) is

def agrees {α ι:Type} (f g : α→ι→α) (s:α) : List ι→Prop
| [] => True
| i::is => f s i=g s i ∧ agrees f g (f s i) is

theorem replay_same {α ι:Type}(f g:α→ι→α)(s:α)(xs:List ι)
 (h:agrees f g s xs):replay f s xs=replay g s xs := by
 induction xs generalizing s with
 | nil=>rfl
 | cons i is ih=>
   have hh : f s i=g s i := h.1
   have htail : agrees f g (f s i) is := h.2
   simp only[replay]
   rw[←hh,ih (f s i) htail]

-- If source data feeding a truly extensional compact evaluator stay
-- equal, both the choice and its computed output stay equal.
theorem factor_signature {α β γ:Type}(proj:α→β)(g:β→γ)(x y:α)
 (h:proj x=proj y):g (proj x)=g (proj y) := congrArg g h

#print axioms no_fit_expanded_history
#print axioms no_fit_header_q
#print axioms enough_slots
#print axioms half_feedback
#print axioms alternate
#print axioms no_singleton_fixed
#print axioms replay_same
#print axioms factor_signature
end ATG.G2284
