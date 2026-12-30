import Std
namespace ROOT2231
-- Exact merge along agreeing shared variables.
theorem merge_bags {I X:Type} (L R:I→Prop) [DecidablePred L]
    (a b:I→X) (agree:∀ i,L i→R i→a i=b i) :
    ∃ c:I→X,(∀ i,L i→c i=a i) ∧ (∀ i,R i→c i=b i) := by
  let c : I→X := fun i=> if L i then a i else b i
  refine ⟨c,?_,?_⟩
  · intro i hi; simp [c,hi]
  · intro i hi
    by_cases h:L i
    · simpa [c,h] using agree i h hi
    · simp [c,h]
theorem preserve_local {I X:Type} (S:I→Prop) (a b:I→X)
    (legal:(I→X)→Prop)
    (locality:∀ a b,(∀ i,S i→a i=b i)→legal a→legal b)
    (h:legal a) (agree:∀ i,S i→a i=b i) : legal b :=
  locality a b agree h
-- Entrywise, scaled exact L1 hybrid estimate for two finite kernels.
theorem hybrid_entry (a b c d:Int) :
    (a*c-b*d).natAbs ≤ (a-b).natAbs*d.natAbs+a.natAbs*(c-d).natAbs := by
  have e : a*c-b*d=(a-b)*d+a*(c-d) := by grind
  rw [e]
  have h:=Int.natAbs_add_le ((a-b)*d) (a*(c-d))
  simpa [Int.natAbs_mul] using h
def sumN {X:Type} (f:X→Nat) : List X→Nat
 | []=>0
 | a::as=>f a+sumN f as
theorem sum_termwise {X:Type} (f g:X→Nat) (xs:List X)
    (h:∀ x∈xs,f x≤g x) : sumN f xs≤sumN g xs := by
 induction xs with
 | nil => simp [sumN]
 | cons a as ih =>
   have h1:=h a (by simp)
   have h2:=ih (fun x hx=>h x (by simp [hx]))
   simp only [sumN];omega
theorem tag_error_bound (bad bad_i tagMass total:Nat)
    (h:bad_i≤bad) (ht:bad*tagMass≤total) : bad_i*tagMass≤total :=
  Nat.le_trans (Nat.mul_le_mul_right tagMass h) ht
-- An actual legal decoded record obtained from any verified projected seed.
theorem verified_bag_seed {S O B:Type} (g:S→B) (proj:B→O)
    (Legal:B→Prop) (hg:∀ s,Legal (g s)) (s:S) (o:O)
    (verified:proj (g s)=o) : ∃ b,Legal b∧proj b=o :=
  ⟨g s,hg s,verified⟩
theorem extraction_overlap (failed invalid joint:Nat)
    (h:failed≤invalid+joint) (he:invalid<failed) : 0<joint := by omega
#print axioms merge_bags
#print axioms preserve_local
#print axioms hybrid_entry
#print axioms sum_termwise
#print axioms tag_error_bound
#print axioms verified_bag_seed
#print axioms extraction_overlap
end ROOT2231
