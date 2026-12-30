import Mathlib.Data.Finset.Card

namespace ATG.Lifted3074

inductive Gate where
  | xor (a b : Nat)
  | and (a b : Nat)
  | not (a : Nat)
  | const (b : Bool)

def Gate.eval (g : Gate) (s : List Bool) : Bool :=
  match g with
  | .xor a b => Bool.xor (s[a]?.getD false) (s[b]?.getD false)
  | .and a b => s[a]?.getD false && s[b]?.getD false
  | .not a => !(s[a]?.getD false)
  | .const b => b

def run : List Gate → List Bool → List Bool
  | [], _ => []
  | g::gs, s => g.eval s :: run gs (s ++ [g.eval s])

def graph : List Gate → List Bool → List Bool → Prop
  | [], _, y => y=[]
  | _::_, _, [] => False
  | g::gs, s, b::bs => b = g.eval s ∧ graph gs (s ++ [b]) bs

theorem unique_graph (gs : List Gate) (x y : List Bool) :
    graph gs x y ↔ y = run gs x := by
  induction gs generalizing x y with
  | nil => simp [graph,run]
  | cons g gs ih =>
    cases y with
    | nil => simp [graph,run]
    | cons b bs =>
      simp only [graph,run,List.cons.injEq]
      constructor
      · rintro ⟨rfl,h⟩
        exact ⟨rfl, (ih _ _).mp h⟩
      · rintro ⟨rfl,h⟩
        exact ⟨rfl, (ih _ _).mpr h⟩

theorem run_length (gs : List Gate) (x : List Bool) :
    (run gs x).length = gs.length := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => simp [run, ih]

def constraints {X : Type} (rows : List (X → Bool)) (x : X) : Bool :=
  rows.foldr (fun r b => Bool.xor (r x) b) false

theorem affine_span_zero {X : Type} (rows : List (X → Bool)) (basis : List (X → Bool))
    (x : X) (hb : ∀ b∈basis, b x = false)
    (span : ∀ r∈rows, ∃ B : List (X → Bool),
      (∀ b∈B, b∈basis) ∧ r x = constraints B x) :
    ∀ r∈rows, r x = false := by
  intro r hr
  obtain ⟨B,hB,he⟩ := span r hr
  rw [he]
  clear he hr r rows span
  induction B with
  | nil => rfl
  | cons b bs ih =>
    simp only [constraints,List.foldr_cons]
    rw [hb b (hB b (by simp))]
    have hh := ih (fun a ha => hB a (by simp [ha]))
    unfold constraints at hh
    rw [hh]
    rfl

theorem lifted_degree_budget (m affine nonlin rank : Nat)
    (h : nonlin + rank < m) :
    affine + 2 * nonlin + rank < m + affine + nonlin := by omega

def lift (gs : List Gate) : List Bool → List Bool × List Bool :=
  fun x => (x,run gs x)

theorem lift_injective (gs : List Gate) : Function.Injective (lift gs) := by
  intro x y h
  exact congrArg Prod.fst h

theorem lifted_even_nonzero (gs : List Gate) (S : Finset (List Bool))
    (zero : List Bool) (hz : zero∈S)
    (even : 2 ∣ (S.map ⟨lift gs,lift_injective gs⟩).card)
    (obs : List Bool → List Bool)
    (hf : ∀ x∈S,obs x=obs zero):
    ∃ δ∈S, δ ≠ zero ∧ graph gs δ (run gs δ) ∧ obs δ=obs zero := by
  rw [Finset.card_map] at even
  have hp : 0 < S.card := Finset.card_pos.mpr ⟨zero,hz⟩
  obtain ⟨k,hk⟩ := even
  have hs : 1 < S.card := by omega
  obtain ⟨δ,hδ,hne⟩ := Finset.exists_mem_ne hs zero
  exact ⟨δ,hδ,hne,(unique_graph gs δ (run gs δ)).mpr rfl,hf δ hδ⟩

#print axioms unique_graph
#print axioms run_length
#print axioms affine_span_zero
#print axioms lifted_degree_budget
#print axioms lift_injective
#print axioms lifted_even_nonzero
end ATG.Lifted3074
