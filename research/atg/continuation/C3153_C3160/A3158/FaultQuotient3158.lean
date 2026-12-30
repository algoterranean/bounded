import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
namespace A3158

/-- Complete legal action relation includes the actual Q validity outcome
on every literal fault-key query. Equal exact causal states must agree. -/
theorem all_action_injective {X K S : Type} (fault : X→K)
    (inj : Function.Injective fault) (summary : X→S)
    (passed : X→K→Bool)
    (unique : ∀ x k,passed x k=false ↔ fault x=k)
    (same : ∀ x y,summary x=summary y→∀ k,passed x k=passed y k) :
    Function.Injective summary := by
  intro x y eq
  have hx := (unique x (fault x)).mpr rfl
  have hy : passed y (fault x)=false := (same x y eq (fault x)).symm.trans hx
  exact inj ((unique y (fault x)).mp hy).symm

/-- Any fixed emitted menu for each initial class must cover its unique
literal missing key, hence number classes times menu capacity pays all x. -/
theorem class_menu_bound {X K : Type} [Fintype X] [DecidableEq X]
    [DecidableEq K] {c r : Nat} (fault : X→K) (inj : Function.Injective fault)
    (summary : X→Fin c) (menu : Fin c→Finset K)
    (bound : ∀ i,(menu i).card≤r)
    (cover : ∀ x,fault x∈menu (summary x)) :
    Fintype.card X≤c*r := by
  classical
  have hsub : (Finset.univ : Finset X).image fault ⊆
      (Finset.univ : Finset (Fin c)).biUnion menu := by
    intro k hk
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hk
    exact Finset.mem_biUnion.mpr ⟨summary x,Finset.mem_univ _,cover x⟩
  calc
    Fintype.card X = ((Finset.univ : Finset X).image fault).card := by
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
    _ ≤ ((Finset.univ : Finset (Fin c)).biUnion menu).card := Finset.card_le_card hsub
    _ ≤ ∑ i:Fin c,(menu i).card := Finset.card_biUnion_le
    _ ≤ ∑ _i:Fin c,r := Finset.sum_le_sum (fun i _ => bound i)
    _ = c*r := by simp [Nat.mul_comm]

/-- Even if a given summary class supports nondeterministic abstract paths,
a fixed genuinely winning path that every fiber member can lift yields
one common concrete literal query menu. -/
theorem one_common_path_bound {X K : Type} [Fintype X] [DecidableEq X]
    [DecidableEq K] {c r : Nat} (fault : X→K) (inj : Function.Injective fault)
    (summary : X→Fin c) (path : Fin c→List K)
    (bound : ∀ i,(path i).length≤r)
    (cover : ∀ x,fault x∈path (summary x)) :
    Fintype.card X≤c*r :=
  class_menu_bound fault inj summary (fun i=>(path i).toFinset)
    (fun i=>le_trans (List.toFinset_card_le _) (bound i))
    (fun x=>List.mem_toFinset.mpr (cover x))

theorem bit_cube_menu_bound {K : Type} [DecidableEq K] {h c r : Nat}
    (fault : (Fin h→Bool)→K) (inj : Function.Injective fault)
    (summary : (Fin h→Bool)→Fin c) (path : Fin c→List K)
    (bound : ∀ i,(path i).length≤r) (cover : ∀ x,fault x∈path (summary x)) :
    2^h≤c*r := by
  have hb:=one_common_path_bound fault inj summary path bound cover
  simpa [Fintype.card_fun] using hb

/-- Independent of number of stages, a global literal action menu must
contain every unique fault key, rather than just an abstract query ID. -/
theorem global_menu_bound {X K : Type} [Fintype X] [DecidableEq X]
    [DecidableEq K] (fault : X→K) (inj : Function.Injective fault)
    (menu : Finset K) (cover : ∀ x,fault x∈menu) :
    Fintype.card X≤menu.card := by
  classical
  have h : (Finset.univ : Finset X).image fault ⊆ menu := by
    intro k hk
    obtain ⟨x,_,rfl⟩:=Finset.mem_image.mp hk
    exact cover x
  calc
    Fintype.card X = ((Finset.univ : Finset X).image fault).card := by
      rw [Finset.card_image_of_injective _ inj,Finset.card_univ]
    _ ≤ menu.card := Finset.card_le_card h

#print axioms all_action_injective
#print axioms class_menu_bound
#print axioms one_common_path_bound
#print axioms bit_cube_menu_bound
#print axioms global_menu_bound
end A3158
