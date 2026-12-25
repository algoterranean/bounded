import PaperIPMMSchedule

namespace PaperI.PMM
open ATG.GuardedGateCompiler PaperI.HardNative
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000

theorem native_read_tree {N k : Nat} (hn:0<N) (j v : Nat) :
    ∃ T : QueryTree N k,HeightLE 1 T ∧
      ∀ G,evaluate G T=true↔EdgeInput N (graphNext G) j v := by
  have hs:v/N%N<N:=Nat.mod_lt _ hn
  have ht:v%N<N:=Nat.mod_lt _ hn
  by_cases h:v/N/N<k
  · let a : Fin k:=⟨v/N/N,h⟩
    let b : Fin N:=⟨v/N%N,hs⟩
    let c : Fin N:=⟨v%N,ht⟩
    refine ⟨.forward a b (fun z=>.leaf (decide (z=c))),fun _=>trivial,?_⟩
    intro G
    unfold EdgeInput graphNext
    rw [dif_pos h,dif_pos hs]
    simp only [evaluate,decide_eq_true_eq]
    exact Fin.ext_iff
  · refine ⟨.leaf (decide (0=v%N)),trivial,?_⟩
    intro G
    unfold EdgeInput graphNext
    rw [dif_neg h]
    simp [evaluate]

/-- Exact original MG family cannot compute the PMM endpoint vector on
any sufficiently large width along a fixed arithmetic progression.
Constants a,V depend only on fixed depth and polynomial exponents.
SmallAtScale is a quantified subpower fan condition, not the lower
bound conclusion. -/
theorem eventual_native_gate_obstruction (H : Nat→Nat) (hH:SmallAtScale H) (d b : Nat) :
    ∃ a V,0<a ∧ ∀ v≥V,∀ B : Nat,1≤B→B≤2^(b*(a*v))→
      ∀ f : Fin (widthN (a*v))→MG,
        (∀ j,depthBound d (f j))→(∀ j,fanBound B (f j))→
        (∀ j,smallBound (H (a*v)) (f j))→(∀ j,noMod (f j))→
        ¬∀ G : Graph (widthN (a*v)) (heightK (a*v)),∀ j,holds 1 (EdgeInput (widthN (a*v)) (graphNext G)) (f j)↔
          Endpoint G (⟨0,Nat.pow_pos (by decide)⟩ : Fin (widthN (a*v))) j := by
  obtain ⟨a,r,ha,hr,V,hV⟩:=eventual_depth_schedule H hH d 1 b
  refine ⟨a,max V (2*r+4),ha,?_⟩
  intro v hv B hB hBmax f hd hfan hh hm
  have hVv:V≤v:=(le_max_left _ _).trans hv
  have hvk:heightK (a*v)≤a*v:=Nat.div_le_self _ _
  have hsc:=hV v hVv (heightK (a*v)) hvk (widthN (a*v)) (by simp [widthN]) B hBmax
  have hs:2*r+4≤v:=(le_max_right _ _).trans hv
  have hA:v≤a*v:=by simpa using Nat.mul_le_mul_right v ha
  have hk:r<heightK (a*v):=by unfold heightK;omega
  have hn:2≤2^v:=by
    have hv1:1≤v:=by omega
    exact Nat.pow_le_pow_right (by decide : 0<2) hv1
  exact gate_depth_obstruction 1 (fun G=>EdgeInput (widthN (a*v)) (graphNext G))
    (native_read_tree (show 0<widthN (a*v) from Nat.pow_pos (by decide))) _ hB hsc f hd hfan hh hm hn hk

#print axioms native_read_tree
#print axioms eventual_native_gate_obstruction
end
end PaperI.PMM
