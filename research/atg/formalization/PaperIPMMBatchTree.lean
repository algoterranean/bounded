import PaperIPMMSelectionBound

/-! Genuine common multi-output vertex-direction tree. Query a finite
list with continuation receiving precisely the accumulated physical
answers. Finite depth is measured in individual vertex queries. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
set_option linter.unusedSimpArgs false
variable {N k : Nat} {α β : Type}

inductive CommonTree (N k : Nat) (α : Type) where
  | leaf : α→CommonTree N k α
  | ask : VQuery N k→(Fin N→CommonTree N k α)→CommonTree N k α

def response (G : Graph N k) : VQuery N k→Fin N
  | .forward j v=>G j v
  | .backward j v=>(G j).symm v

def revealed (q : VQuery N k) (v : Fin N) : Edge N k :=
  match q with
  | .forward j w=>⟨j,w,v⟩
  | .backward j w=>⟨j,v,w⟩

theorem revealed_response (G : Graph N k) (q : VQuery N k) :
    revealed q (response G q)=answerEdge G q := by cases q <;> rfl

def commonEval (G : Graph N k) : CommonTree N k α→α
  | .leaf a=>a
  | .ask q f=>commonEval G (f (response G q))

def CommonHeight : Nat→CommonTree N k α→Prop
  | _,.leaf _=>True
  | 0,.ask _ _=>False
  | d+1,.ask _ f=>∀ v,CommonHeight d (f v)

theorem commonHeight_mono (T : CommonTree N k α) (d e : Nat) (h:d≤e) (ht:CommonHeight d T) : CommonHeight e T := by
  induction T generalizing d e with
  | leaf=>cases e <;> trivial
  | ask q f ih=>
    cases d with
    | zero=>contradiction
    | succ d=>
      cases e with
      | zero=>omega
      | succ e=>exact fun v=>ih v d e (by omega) (ht v)

def batchTree (L : List (VQuery N k)) (E : Finset (Edge N k))
    (next : Finset (Edge N k)→CommonTree N k α) : CommonTree N k α :=
  match L with
  | []=>next E
  | q::L=>.ask q fun v=>batchTree L (insert (revealed q v) E) next

theorem batchTree_eval (G : Graph N k) (L : List (VQuery N k)) (E : Finset (Edge N k))
    (next : Finset (Edge N k)→CommonTree N k α) :
    commonEval G (batchTree L E next)=commonEval G (next (E∪answers G L.toFinset)) := by
  induction L generalizing E with
  | nil=>simp [batchTree,answers]
  | cons q L ih=>
    simp only [batchTree,commonEval,ih,revealed_response,List.toFinset_cons,answers,Finset.image_insert]
    congr 2
    ext e
    simp [or_assoc,or_left_comm]

theorem batchTree_height (L : List (VQuery N k)) (E : Finset (Edge N k))
    (next : Finset (Edge N k)→CommonTree N k α) (d : Nat) (h:∀ A,CommonHeight d (next A)) :
    CommonHeight (L.length+d) (batchTree L E next) := by
  induction L generalizing E with
  | nil=>simpa [batchTree] using h E
  | cons q L ih=>
    rw [List.length_cons,show L.length+1+d=L.length+d+1 by omega]
    exact fun v=>ih _

def projectCommon (f : α→Bool) : CommonTree N k α→QueryTree N k
  | .leaf a=>.leaf (f a)
  | .ask (.forward j v) g=>.forward j v fun w=>projectCommon f (g w)
  | .ask (.backward j v) g=>.backward j v fun w=>projectCommon f (g w)

theorem projectCommon_eval (G : Graph N k) (f : α→Bool) (T : CommonTree N k α) :
    evaluate G (projectCommon f T)=f (commonEval G T) := by
  induction T with
  | leaf=>rfl
  | ask q g ih=>cases q <;> exact ih _

theorem projectCommon_height (f : α→Bool) (T : CommonTree N k α) (d : Nat) (h:CommonHeight d T) :
    HeightLE d (projectCommon f T) := by
  induction T generalizing d with
  | leaf=>cases d <;> trivial
  | ask q g ih=>
    cases d with
    | zero=>contradiction
    | succ d=>cases q <;> exact fun v=>ih v d (h v)

#print axioms revealed_response
#print axioms commonHeight_mono
#print axioms batchTree_eval
#print axioms batchTree_height
#print axioms projectCommon_eval
#print axioms projectCommon_height
end
end PaperI.PMM
