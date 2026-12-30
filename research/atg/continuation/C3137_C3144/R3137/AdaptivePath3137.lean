import SourceFrontier3129
namespace AdaptivePath3137

/-- Actual adaptive source decision tree; the predicate at a node can
    inspect a different index or circuit dependency than alternate branches. -/
inductive Tree (α β:Type) where
  | leaf : (α→β) → Tree α β
  | node : (α→Bool) → Tree α β → Tree α β → Tree α β

def evaluate (x:α) : Tree α β → β
  | .leaf f => f x
  | .node p l r => if p x then evaluate x r else evaluate x l

abbrev Test (α:Type) := (α→Bool)×Bool

def Matches (tests:List (Test α)) (x:α) : Prop :=
  ∀ t∈tests,t.1 x=t.2

/-- A path proof need only justify its current predicate on the preceding
    matched domain, not on alternative branches. At leaf, exact projection
    factorization is also local to that path. -/
inductive Certified (α β:Type) :
    (α→Prop) → Tree α β → List (Test α) → (α→β) → Prop where
  | leaf (S) (f g:α→β) (h:∀ x,S x→f x=g x) :
      Certified α β S (.leaf f) [] g
  | left (S) (p q:α→Bool) (l r:Tree α β) (ts) (g)
      (h:∀ x,S x→p x=q x)
      (hc:Certified α β (fun x=>S x ∧ q x=false) l ts g) :
      Certified α β S (.node p l r) ((q,false)::ts) g
  | right (S) (p q:α→Bool) (l r:Tree α β) (ts) (g)
      (h:∀ x,S x→p x=q x)
      (hc:Certified α β (fun x=>S x ∧ q x=true) r ts g) :
      Certified α β S (.node p l r) ((q,true)::ts) g

theorem matches_cons (x:α)(q:α→Bool)(b:Bool)(ts:List (Test α)) :
    Matches ((q,b)::ts) x ↔ q x=b ∧ Matches ts x := by
  constructor
  · intro h
    exact ⟨h (q,b) (by simp),fun t ht=>h t (by simp [ht])⟩
  · rintro ⟨hq,ht⟩ t hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact hq
    · exact ht t hm

theorem certified_evaluate {S:α→Prop}{T:Tree α β}{ts:List (Test α)}{g:α→β}
    (hc:Certified α β S T ts g)(x:α)(hs:S x)(hm:Matches ts x) :
    evaluate x T=g x := by
  induction hc with
  | leaf S f g h => exact h x hs
  | left S p q l r ts g h hc ih =>
    obtain ⟨hq,ht⟩:=(matches_cons x q false ts).mp hm
    have hp:p x=false := by rw [h x hs,hq]
    simpa [evaluate,hp] using ih ⟨hs,hq⟩ ht
  | right S p q l r ts g h hc ih =>
    obtain ⟨hq,ht⟩:=(matches_cons x q true ts).mp hm
    have hp:p x=true := by rw [h x hs,hq]
    simpa [evaluate,hp] using ih ⟨hs,hq⟩ ht

theorem same_path_same_key {S:α→Prop}{T:Tree α β}{ts:List (Test α)}{g:α→β}
    (hc:Certified α β S T ts g)(x y:α)(hx:S x)(hy:S y)
    (mx:Matches ts x)(my:Matches ts y)(he:g x=g y) :
    evaluate x T=evaluate y T := by
  rw [certified_evaluate hc x hx mx,certified_evaluate hc y hy my,he]

/-- Sharp failure if a single branch predicate is an OR of all active bits:
    matching its all-zero outcome has exactly a singleton fiber. -/
theorem or_zero (xs:List Bool)(h:xs.any id=false) :
    xs=List.replicate xs.length false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases x
    · simp only [List.any_cons,id_eq,Bool.false_or] at h
      simp only [List.length_cons,List.replicate_succ,List.cons.injEq,true_and]
      exact ih h
    · simp at h

/-- Concrete selected path checks (parity then product) admit a nonzero
    input preserving the exact current path. -/
def Path4 (a b c d:Bool) : Bool := !(Bool.xor a b) && !(c&&d)

theorem repair_path4 : Path4 true true false false=true := by decide

theorem path4_count :
    ((([false,true].flatMap fun a=>[false,true].flatMap fun b=>
       [false,true].flatMap fun c=>[false,true].map fun d=>Path4 a b c d)).filter id).length=6 := by decide

/-- Instantiation of actual retained body injection on an off-path literal
    source is exact, not a parity surrogate for those keys. -/
theorem actual_offpath_key (m:Nat)(a b:List Bool)
    (h:SourceFrontier3129.key m a=SourceFrontier3129.key m b) : a=b :=
  SourceFrontier3129.key_injective m a b h

#print axioms matches_cons
#print axioms certified_evaluate
#print axioms same_path_same_key
#print axioms or_zero
#print axioms repair_path4
#print axioms path4_count
#print axioms actual_offpath_key
end AdaptivePath3137
