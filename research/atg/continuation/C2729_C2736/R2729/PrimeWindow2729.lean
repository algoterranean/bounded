import WindowDesign2729
import Mathlib.Algebra.Field.ZMod
namespace R2729
open ATG.PaperII
variable (p:Nat) [Fact p.Prime] [NeZero p]
/-- Both distinctness and overlap are now for the actual field F_p and
the actual fixed physical triple code, not a presumed generic design. -/
theorem prime_window_design (N A B:Nat) {n m:Nat} {c d x y:Word}
    (hn:n≤N^A) (hm:m≤N^A) (hc:c.length≤B) (hd:d.length≤B)
    (hx:x.length=n) (hy:y.length=m)
    (hne:¬(n=m ∧ c=d ∧ x=y))
    (hp:2*capacity N A B<p) :
    let J := graphBlock (windowPoly (ZMod p) N A B n c x)
    let K := graphBlock (windowPoly (ZMod p) N A B m d y)
    J.card=p ∧ K.card=p ∧ J≠K ∧ (J∩K).card≤2*capacity N A B := by
  dsimp
  have h1:=graphBlock_card (windowPoly (ZMod p) N A B n c x)
  have h2:=graphBlock_card (windowPoly (ZMod p) N A B m d y)
  rw [ZMod.card] at h1 h2
  have ho:=window_overlap (ZMod p) N A B hn hm hc hd hx hy hne
  refine ⟨h1,h2,?_,ho⟩
  intro he
  rw [←he,Finset.inter_self,h1] at ho
  omega
#print axioms prime_window_design
end R2729
