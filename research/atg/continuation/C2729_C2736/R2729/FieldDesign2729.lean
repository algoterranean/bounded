import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.ZMod.Basic
namespace R2729
open Polynomial
variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

def graphBlock (f : F[X]) : Finset (F×F) :=
  Finset.univ.image (fun u : F => (u,f.eval u))

theorem graphBlock_card (f:F[X]) : (graphBlock f).card=Fintype.card F := by
  unfold graphBlock
  rw [Finset.card_image_of_injective]
  · simp
  · intro x y h
    exact congrArg Prod.fst h

theorem overlap_roots (f g:F[X]) (h:f≠g) :
    (graphBlock f ∩ graphBlock g).card≤(f-g).natDegree := by
  classical
  let R := (f-g).roots.toFinset
  let T : Finset (F×F) := R.image (fun u=> (u,f.eval u))
  have hs : graphBlock f ∩ graphBlock g ⊆ T := by
    intro z hz
    obtain ⟨hf,hg⟩ := Finset.mem_inter.mp hz
    obtain ⟨u,_,hu⟩ := Finset.mem_image.mp hf
    obtain ⟨v,_,hv⟩ := Finset.mem_image.mp hg
    have he : u=v := congrArg Prod.fst (hu.trans hv.symm)
    subst v
    have hev : f.eval u=g.eval u := congrArg Prod.snd (hu.trans hv.symm)
    apply Finset.mem_image.mpr
    refine ⟨u,?_,hu⟩
    change u ∈ (f-g).roots.toFinset
    rw [Multiset.mem_toFinset,Polynomial.mem_roots (sub_ne_zero.mpr h)]
    unfold Polynomial.IsRoot
    rw [Polynomial.eval_sub,hev,sub_self]
  calc
    (graphBlock f ∩ graphBlock g).card≤T.card := Finset.card_le_card hs
    _ ≤ R.card := Finset.card_image_le
    _ ≤ (f-g).roots.card := Multiset.toFinset_card_le _
    _ ≤ (f-g).natDegree := Polynomial.card_roots' _

theorem overlap_degree (f g:F[X]) (h:f≠g) (d:Nat)
    (hf:f.natDegree≤d) (hg:g.natDegree≤d) :
    (graphBlock f ∩ graphBlock g).card≤d :=
  le_trans (overlap_roots f g h) (le_trans (Polynomial.natDegree_sub_le _ _) (max_le hf hg))

theorem blocks_distinct (f g:F[X]) (h:f≠g) (d:Nat)
    (hf:f.natDegree≤d) (hg:g.natDegree≤d) (hd:d<Fintype.card F) :
    graphBlock f≠graphBlock g := by
  intro he
  have hb:=overlap_degree f g h d hf hg
  rw [←he,Finset.inter_self,graphBlock_card] at hb
  exact (not_le_of_gt hd) hb
#print axioms graphBlock_card
#print axioms overlap_roots
#print axioms overlap_degree
#print axioms blocks_distinct
end R2729
