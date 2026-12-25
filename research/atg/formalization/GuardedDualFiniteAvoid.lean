import GuardedDualFiberLower

/-! Actual paired finite-portfolio counterinput from conditional fiber
bounds. The packed carrier is constructed once, and each program is
tested on this same carrier. -/
namespace ATG.GuardedDualPrograms
open ATG.GuardedOrbitCover ATG.CoordinateResourcePrograms
open ATG.CanonicalStrings ATG.NonstandardStrings ATGPaperIIIModSyntax
open Filter
noncomputable section
local instance propDecFinite (p : Prop) : Decidable p := Classical.propDecidable p

theorem finite_union_card {T : Type*} [Fintype T] [DecidableEq T] (k : Nat)
    (P : Fin k→T→Prop) [∀ j x,Decidable (P j x)] :
    (Finset.univ.filter (fun x=>∃ j,P j x)).card ≤
      ∑ j : Fin k,(Finset.univ.filter (P j)).card := by
  classical
  have he : (Finset.univ.filter (fun x=>∃ j,P j x)) =
      Finset.univ.biUnion (fun j : Fin k=>Finset.univ.filter (P j)) := by
    ext x
    simp
  rw [he]
  exact Finset.card_biUnion_le

theorem union_third {T : Type*} [Fintype T] [DecidableEq T] (k : Nat)
    (P : Fin k→T→Prop) [∀ j x,Decidable (P j x)]
    (h : ∀ j:Fin k,3*k*(Finset.univ.filter (P j)).card≤Fintype.card T) :
    3*(Finset.univ.filter (fun x=>∃ j,P j x)).card≤Fintype.card T := by
  classical
  by_cases hk:k=0
  · subst k; simp
  have hu := finite_union_card k P
  have hs : 3*k*(∑ j:Fin k,(Finset.univ.filter (P j)).card)≤k*Fintype.card T := by
    rw [Finset.mul_sum]
    calc
      _≤∑ _j:Fin k,Fintype.card T := Finset.sum_le_sum (fun j _=>h j)
      _=_ := by simp
  have hs' : k*(3*(∑ j:Fin k,(Finset.univ.filter (P j)).card))≤k*Fintype.card T := by
    simpa only [Nat.mul_assoc,Nat.mul_comm 3 k] using hs
  exact (Nat.mul_le_mul_left 3 hu).trans (Nat.le_of_mul_le_mul_left hs' (by omega))

theorem pointwise_pair_avoid (G : DualParams) (n N₁ N₂ k : Nat)
    [NeZero G.p] [NeZero G.q]
    (h₁ : N₁*(G.p-1)=G.leftN n) (h₂ : N₂*(G.q-1)=G.rightN n)
    (hcap : G.leftN n+G.rightN n≤n+2)
    (hleft : ∀ (j:Fin k) (y:Fin N₂→ZMod G.q),
      3*k*((Finset.univ : Finset (Fin N₁→ZMod G.p)).filter
        (fun x=>fiberSuccess G false n (groupBits y) (groupBits x) (programAt j.val))).card≤
        Fintype.card (Fin N₁→ZMod G.p))
    (hright : ∀ (j:Fin k) (x:Fin N₁→ZMod G.p),
      3*k*((Finset.univ : Finset (Fin N₂→ZMod G.q)).filter
        (fun y=>fiberSuccess G true n (groupBits x) (groupBits y) (programAt j.val))).card≤
        Fintype.card (Fin N₂→ZMod G.q)) :
    ∃ X : List Bool,X.length≤n+2 ∧ ∀ j<k,pairAvoids G n X (programAt j) := by
  classical
  let A (x:Fin N₁→ZMod G.p) (y:Fin N₂→ZMod G.q) :=
    ∃ j:Fin k,fiberSuccess G false n (groupBits y) (groupBits x) (programAt j.val)
  let B (x:Fin N₁→ZMod G.p) (y:Fin N₂→ZMod G.q) :=
    ∃ j:Fin k,fiberSuccess G true n (groupBits x) (groupBits y) (programAt j.val)
  have ha : ∀ y,3*((Finset.univ : Finset (Fin N₁→ZMod G.p)).filter (fun x=>A x y)).card≤_ :=
    fun y=>union_third k (fun j x=>fiberSuccess G false n (groupBits y) (groupBits x) (programAt j.val))
      (fun j=>hleft j y)
  have hb : ∀ x,3*((Finset.univ : Finset (Fin N₂→ZMod G.q)).filter (fun y=>B x y)).card≤_ :=
    fun x=>union_third k (fun j y=>fiberSuccess G true n (groupBits x) (groupBits y) (programAt j.val))
      (fun j=>hright j x)
  obtain ⟨x,y,hx,hy⟩:=conditional_pair_avoidance A B ha hb
  refine ⟨groupBits x++groupBits y,?_,fun j hj=>?_⟩
  · simpa [groupBits_length,h₁,h₂] using hcap
  have hA := fun h=>hx ⟨⟨j,hj⟩,h⟩
  have hB := fun h=>hy ⟨⟨j,hj⟩,h⟩
  exact ⟨hA,hB⟩

#print axioms finite_union_card
#print axioms union_third
#print axioms pointwise_pair_avoid
end
end ATG.GuardedDualPrograms
