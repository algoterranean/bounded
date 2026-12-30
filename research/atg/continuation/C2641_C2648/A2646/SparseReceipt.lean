import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Nat.Basic
namespace ATG.Degree2638

theorem no_collision_bound {X:Type} [Fintype X] (V:X→Prop) [DecidablePred V]
    (s:Nat) (h:¬∃ f:Fin (s+1)→X,Function.Injective f ∧ ∀j,V (f j)) :
    Fintype.card {x // V x}≤s:=by
  by_contra! hn
  have hh:Fintype.card (Fin (s+1))≤Fintype.card {x//V x}:=by
    simpa using hn
  obtain ⟨e⟩:=Function.Embedding.nonempty_of_card_le hh
  apply h
  refine ⟨fun j=>(e j).val,?_ ,fun j=>(e j).property⟩
  intro j k hj
  exact e.injective (Subtype.ext hj)

theorem sparse_count_zero (c s k:Nat) (hb:c≤s) (hgap:s<2^k)
    (hd:2^k∣c):c=0:=by
  by_contra hc
  have hh:=Nat.le_of_dvd (show 0<c by omega) hd
  omega

theorem fiber_safe {X Y:Type} [Fintype X] (V:X→Y→Prop)
    [∀ y,DecidablePred (fun x=>V x y)] (s k:Nat) (hgap:s<2^k)
    (hcollision:∀ y,¬∃f:Fin (s+1)→X,Function.Injective f ∧∀ j,V (f j) y)
    (hcount:∀ y,2^k∣Fintype.card {x // V x y}) :
    ∀ x y,¬V x y:=by
  intro x y hv
  have hb:=no_collision_bound (fun x=>V x y) s (hcollision y)
  have hz : Fintype.card {x // V x y}=0 := sparse_count_zero _ s k hb hgap (hcount y)
  let i : {x // V x y}:=⟨x,hv⟩
  have hp : 0<Fintype.card {x // V x y}:=Fintype.card_pos_iff.mpr ⟨i⟩
  rw [hz] at hp
  omega

#print axioms no_collision_bound
#print axioms sparse_count_zero
#print axioms fiber_safe
end ATG.Degree2638
