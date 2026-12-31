import Std
namespace A3238
variable {X Y A B Z V : Type}
variable (ask : List Z → X × A) (f : X → Y) (up : X → A → B)
variable (map : X → V → Z)
variable (QX : X → A → Z → Prop) (QY : Y → B → V → Prop)

def extend (h : List Z) (v : V) : List Z := h ++ [map (ask h).1 v]

def liftHist (h : List Z) (vs : List V) : List Z :=
  vs.foldl (extend ask map) h

def targetAsk (h : List Z) (vs : List V) : Y × B :=
  let x := ask (liftHist ask map h vs)
  (f x.1, up x.1 x.2)

def passesX (h : List Z) : List Z → Prop
  | [] => True
  | z::zs => QX (ask h).1 (ask h).2 z ∧ passesX (h++[z]) zs

def passesY (h : List Z) : List V → Prop
  | [] => True
  | v::vs => QY (f (ask h).1) (up (ask h).1 (ask h).2) v ∧
      passesY (extend ask map h v) vs

def mapped (h : List Z) : List V → List Z
  | [] => []
  | v::vs => map (ask h).1 v :: mapped (extend ask map h v) vs

theorem mapped_length (h : List Z) (vs : List V) :
    (mapped ask map h vs).length = vs.length := by
  induction vs generalizing h with
  | nil => rfl
  | cons v vs ih => simp [mapped,ih]

theorem target_image (h : List Z) (vs : List V) :
    ∃ x, (targetAsk ask f up map h vs).1=f x := by
  exact ⟨(ask (liftHist ask map h vs)).1,rfl⟩

theorem allpass_transfer
    (bridge : ∀ x a v, QY (f x) (up x a) v → QX x a (map x v))
    (h : List Z) (vs : List V) (hp : passesY ask f up map QY h vs) :
    passesX ask QX h (mapped ask map h vs) := by
  induction vs generalizing h with
  | nil => trivial
  | cons v vs ih =>
      exact ⟨bridge _ _ _ hp.1, ih (extend ask map h v) hp.2⟩

theorem winning_rounds
    (bridge : ∀ x a v, QY (f x) (up x a) v → QX x a (map x v))
    (r : Nat)
    (win : ∀ zs : List Z, zs.length=r → ¬ passesX ask QX [] zs) :
    ∀ vs : List V, vs.length=r → ¬ passesY ask f up map QY [] vs := by
  intro vs hn hp
  apply win (mapped ask map [] vs)
  · rw [mapped_length,hn]
  · exact allpass_transfer ask f up map QX QY bridge [] vs hp

#print axioms mapped_length
#print axioms target_image
#print axioms allpass_transfer
#print axioms winning_rounds
end A3238
