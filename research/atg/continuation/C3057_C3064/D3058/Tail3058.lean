import Mathlib.Data.Finset.Card
namespace ATG.Tail3058
variable {X Y : Type} [DecidableEq X]

omit [DecidableEq X] in
theorem private_tail_unread (tail probes : Finset X)
    (p : Nat) (ht : p<tail.card) (hp : probes.card≤p) :
    ∃ row ∈ tail, row ∉ probes :=
  Finset.exists_mem_notMem_of_card_lt_card (lt_of_le_of_lt hp ht)

theorem patch_preserves_probes (old : X→Y) (row : X) (replacement : Y)
    (probes : Finset X) (h : row ∉ probes) :
    ∀ x ∈ probes, (if x=row then replacement else old x)=old x := by
  intro x hx
  have hn : x≠row := fun he => h (he ▸ hx)
  simp [hn]

theorem patch_preserves_other_run (old : X→Y) (row : X) (replacement : Y)
    (tail used : Finset X) (hr : row∈tail)
    (disjoint : Disjoint tail used) :
    ∀ x ∈ used, (if x=row then replacement else old x)=old x := by
  have h : row∉used := fun hmem => (Finset.disjoint_left.mp disjoint hr hmem)
  exact patch_preserves_probes old row replacement used h

theorem linear_reserve (q r p L attempts per : Nat)
    (budget : 1+2^r*(2*p+L+r*(p+3)+1)<q)
    (ha : attempts≤2^r) (hp : per≤2*p+L+r*(p+3)+1) :
    1+attempts*per<q := by
  exact lt_of_le_of_lt (Nat.add_le_add_left (Nat.mul_le_mul ha hp) 1) budget

#print axioms private_tail_unread
#print axioms patch_preserves_probes
#print axioms patch_preserves_other_run
#print axioms linear_reserve
end ATG.Tail3058
