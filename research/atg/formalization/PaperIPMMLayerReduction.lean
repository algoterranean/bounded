import PaperIPMMPinned
import PaperIPMMTreeDNF

/-! One full circuit-layer reduction, with arbitrary fan-in and mixed
AND/OR gates. Child computations already represented by bounded-height
query trees are converted to positive DNFs of either output sign.
Simultaneous switching uses the number of parent gates, not number
of terms in the DNF or number of children. -/
namespace PaperI.PMM
open scoped Classical BigOperators
noncomputable section
set_option maxHeartbeats 1600000
variable {N k J l s r : Nat}

def layerFamily (a : Fin J→Nat) (sign : Fin J→Bool) (T : ∀ j,Fin (a j)→QueryTree N k) : Family N k J :=
  fun j=>(List.ofFn fun i =>treeDNF (sign j) (T j i)).flatten

theorem layerFamily_width (a : Fin J→Nat) (sign : Fin J→Bool) (T : ∀ j,Fin (a j)→QueryTree N k)
    (ht:∀ j i,HeightLE r (T j i)) : ∀ j t,t∈layerFamily a sign T j→t.length≤r := by
  intro j t hm
  simp only [layerFamily,List.mem_flatten,List.mem_ofFn] at hm
  obtain ⟨L,⟨i,rfl⟩,hi⟩:=hm
  exact treeDNF_width _ _ _ (ht j i) t hi

theorem layerFamily_truth (a : Fin J→Nat) (sign : Fin J→Bool) (T : ∀ j,Fin (a j)→QueryTree N k)
    (G : Graph N k) (j : Fin J) :
    childTrue (layerFamily a sign T) (edges G) j↔∃ i,evaluate G (T j i)=sign j := by
  constructor
  · rintro ⟨t,ht,hc⟩
    simp only [layerFamily,List.mem_flatten,List.mem_ofFn] at ht
    obtain ⟨L,⟨i,rfl⟩,hi⟩:=ht
    exact ⟨i,(treeDNF_eval G _ _).mp ⟨t,hi,hc⟩⟩
  · rintro ⟨i,hi⟩
    obtain ⟨t,ht,hc⟩:=(treeDNF_eval G _ _).mpr hi
    exact ⟨t,List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,ht⟩,hc⟩

def parentValue (a : Fin J→Nat) (sign : Fin J→Bool) (T : ∀ j,Fin (a j)→QueryTree N k)
    (G : Graph N k) (j : Fin J) : Prop :=
  if sign j then ∃ i,evaluate G (T j i)=true else ∀ i,evaluate G (T j i)=true

theorem layerFamily_parent (a : Fin J→Nat) (sign : Fin J→Bool) (T : ∀ j,Fin (a j)→QueryTree N k)
    (G : Graph N k) (j : Fin J) (b : Bool)
    (hb:b=true↔childTrue (layerFamily a sign T) (edges G) j) :
    (if sign j then b else !b)=true↔parentValue a sign T G j := by
  rw [layerFamily_truth] at hb
  cases h:sign j
  · rw [h] at hb
    simp only [parentValue,h,Bool.false_eq_true,if_false,Bool.not_eq_true']
    constructor
    · intro h' i
      cases hh:evaluate G (T j i)
      · have hbad:=hb.mpr ⟨i,hh⟩
        simp [h'] at hbad
      · rfl
    · intro hp
      cases hh:b
      · rfl
      · obtain ⟨i,hi⟩:=hb.mp hh
        rw [hp i] at hi
        contradiction
  · rw [h] at hb
    simpa [parentValue,h] using hb

theorem actual_layer_reduction (root : Fin N) (a : Fin J→Nat) (sign : Fin J→Bool)
    (T : ∀ j,Fin (a j)→QueryTree N k) (ht:∀ j i,HeightLE r (T j i))
    (hl:0<l) (hs:s≤l) (hN:l≤N) (hroom:2*(r*s)*(r*s)≤l)
    (hscale:N*scaleNumerator k J l r s<(N+1-s)^s) :
    ∃ R : Restriction N k l,root∈R.live 0 ∧
      ∃ U : Fin J→QueryTree l k,(∀ j,HeightLE (r*(4*r*s)) (U j)) ∧
        ∀ G : Completion R,∀ j,evaluate (residualGraph R G) (U j)=true↔parentValue a sign T G.val j := by
  obtain ⟨R,hroot,hgood⟩:=exists_pinned_good root (layerFamily a sign T) hl hroom hs hN hscale
  let H0 : Completion R:=(completionGraphEquiv R).symm (fun _=>Equiv.refl _)
  obtain ⟨C,hC,hcorr⟩:=actual_common_switching H0 (layerFamily a sign T) (layerFamily_width a sign T ht) hgood
  let proj (j : Fin J) (b : Fin J→Bool):Bool:=if sign j then b j else !(b j)
  refine ⟨R,hroot,fun j=>residualTree R (projectCommon (proj j) C),
    fun j=>residualTree_height _ _ _ (projectCommon_height _ _ _ hC),?_⟩
  intro G j
  rw [residualTree_eval,projectCommon_eval]
  exact layerFamily_parent a sign T G.val j (commonEval G.val C j) (hcorr G j)

#print axioms layerFamily_width
#print axioms layerFamily_truth
#print axioms layerFamily_parent
#print axioms actual_layer_reduction
end
end PaperI.PMM
