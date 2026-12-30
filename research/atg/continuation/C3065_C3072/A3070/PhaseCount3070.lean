import PaperII
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace A3070
open ATG.PaperII
open scoped BigOperators
noncomputable section

/-- Exact scalar linear recurrence. Identity on a full paid order window
    is sufficient for eventual identity; no spectral decision hidden. -/
theorem zero_window (d z:Nat)(f:Nat→Int)(c:Fin d→Int)
    (rec:∀ n,f (n+d)=∑ i:Fin d,c i*f (n+i))
    (hz:∀ i<d,f (z+i)=0):
    ∀ k,f (z+k)=0:=by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih=>
    by_cases h:k<d
    · exact hz k h
    · have hh:d≤k:=by omega
      have he:z+k=(z+(k-d))+d:=by omega
      rw [he,rec]
      apply Finset.sum_eq_zero
      intro i _
      have hi:k-d+(i:Nat)<k:=by have := i.isLt;omega
      have hidx:z+(k-d)+(i:Nat)=z+(k-d+(i:Nat)):=by omega
      rw [hidx,ih _ hi,Int.mul_zero]

def phaseUnion (q:Nat)(roots:Nat→Finset Nat):Finset Nat:=
  (Finset.range q).biUnion (fun a=>(roots a).image (fun k=>q*k+a))

theorem phaseUnion_card (q D:Nat)(roots:Nat→Finset Nat)(hr:∀ a<q,(roots a).card≤D):
    (phaseUnion q roots).card≤q*D:=by
  unfold phaseUnion
  simpa using Finset.card_biUnion_le_card_mul (Finset.range q)
    (fun a=>(roots a).image (fun k=>q*k+a)) D
    (fun a ha=>Finset.card_image_le.trans (hr a (Finset.mem_range.mp ha)))

theorem phaseUnion_mem (q m:Nat)(hq:0<q)(roots:Nat→Finset Nat)
    (h:m/q∈roots (m%q)):m∈phaseUnion q roots:=by
  unfold phaseUnion
  refine Finset.mem_biUnion.mpr ⟨m%q,Finset.mem_range.mpr (Nat.mod_lt _ hq),?_⟩
  exact Finset.mem_image.mpr ⟨m/q,h,by have := Nat.mod_add_div m q;omega⟩

/-- An explicitly paid finite residue-phase count supplies the literal
    historical PCM CountModulus, allowing actual phase root menus. -/
theorem phase_count_modulus {W:Type}(V:W→W→Bool)(h:Nat→Nat→W)(g:Nat→W)(S:Nat→Prop)
    (q D:Nat→Nat)(roots:Nat→Nat→Finset Nat)(hq:∀ j,0<q j)
    (hr:∀ j a,a<q j→(roots j a).card≤D j)
    (hs:∀ j m,S m→V (g m) (h j m)=true→m/(q j)∈roots j (m%(q j))):
    CountModulus V h g S (fun j=>some (q j*D j)):=by
  intro j _
  let R:=phaseUnion (q j) (roots j)
  refine ⟨q j*D j,rfl,R.toList,Finset.nodup_toList _,?_,?_⟩
  · rw [Finset.length_toList]
    exact phaseUnion_card _ _ _ (hr j)
  · intro m hm hv
    rw [Finset.mem_toList]
    exact phaseUnion_mem _ _ (hq j) _ (hs j m hm hv)

#print axioms zero_window
#print axioms phaseUnion_card
#print axioms phaseUnion_mem
#print axioms phase_count_modulus
end
end A3070
