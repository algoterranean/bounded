import Std
/-! Local violation routing for equality proof steps. These elementary
facts apply to arbitrary total algebras, not only standard arithmetic. -/
namespace ATG.PaperII.ProofRouter1506

theorem trans_violation {α:Type} (a b c:α) (h:a≠c):a≠b∨b≠c:=by
  classical
  by_cases e:a=b
  · exact Or.inr (fun hbc=>h (e.trans hbc))
  · exact Or.inl e

theorem congr_violation {α:Type} {n:Nat} (f:(Fin n→α)→α)
    (x y:Fin n→α) (h:f x≠f y):∃ j,x j≠y j:=by
  classical
  apply Classical.byContradiction
  intro hno
  have he:x=y:=by
    funext j
    apply Classical.byContradiction
    intro hf
    exact hno ⟨j,hf⟩
  exact h (congrArg f he)

/-- Test only first k−1 children. Last child is default. -/
def route : List Bool→Nat
  | []=>0
  | [_]=>0
  | x::y::ys=>if x then 0 else 1+route (y::ys)

theorem route_violated (xs:List Bool) (h:true∈xs):
    route xs<xs.length ∧ xs[route xs]?=some true:=by
  induction xs with
  | nil=>simp at h
  | cons x xs ih=>
    cases xs with
    | nil=>
      have hx:x=true:=by simpa using h
      subst x
      decide
    | cons y ys=>
      cases x
      · have htail:true∈y::ys:=by simpa using h
        have ⟨hlt,hget⟩:=ih htail
        constructor
        · change 1+route (y::ys)<(false::y::ys).length
          simp only [List.length_cons] at *
          omega
        · change (false::y::ys)[1+route (y::ys)]?=some true
          rw [Nat.add_comm 1,List.getElem?_cons_succ]
          exact hget
      · simp [route]

theorem route_default_last (n:Nat) : route (List.replicate n false++[true])=n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    cases n with
    | zero=>rfl
    | succ n=>
      change 1+route (List.replicate (n+1) false++[true])=n+2
      rw [ih]
      omega

#print axioms trans_violation
#print axioms congr_violation
#print axioms route_violated
#print axioms route_default_last
end ATG.PaperII.ProofRouter1506
