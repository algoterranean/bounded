import PaperIPMMGateLocal
namespace PaperI.PMM
open ATG.GuardedGateCompiler PaperI.HardNative
open scoped Classical
noncomputable section
set_option maxHeartbeats 2200000
variable {N k m H l s r : Nat}

theorem gate_layer_reduction (root : Fin N) (f : Fin m→MG)
    (T : ∀ j,Fin (gateArity (f j))→QueryTree N k) (ht:∀ j i,HeightLE r (T j i))
    (hm:∀ j,noMod (f j)) (hh:∀ j,smallBound H (f j))
    (I : Graph N k→Nat→Nat→Prop) (p : Nat)
    (hc:∀ G j i,evaluate G (T j i)=true↔holds p (I G) (gateChild (f j) i))
    (hl:0<l) (hs:s≤l) (hN:l≤N) (hroom:2*(r*s)*(r*s)≤l)
    (hscale:N*m*scaleNumerator k (H+1) l r s<(N+1-s)^s) :
    ∃ R : Restriction N k l,root∈R.live 0 ∧
      ∃ U : Fin m→QueryTree l k,(∀ j,HeightLE (r*(4*r*s)) (U j)) ∧
        ∀ G : Completion R,∀ j,evaluate (residualGraph R G) (U j)=true↔holds p (I G.val) (f j) := by
  let F : Fin m→Family N k (H+1):=fun j=>localFamily (f j) (T j)
  obtain ⟨R,hroot,hgood⟩:=exists_common_pinned_good root F hl hroom hs hN hscale
  let H0 : Completion R:=(completionGraphEquiv R).symm (fun _=>Equiv.refl _)
  have hex (j:Fin m):∃ C : CommonTree N k (Fin (H+1)→Bool),CommonHeight (r*(4*r*s)) C ∧
    ∀ G : Completion R,∀ i,commonEval G.val C i=true↔childTrue (F j) (edges G.val) i :=
    actual_common_switching H0 (F j) (localFamily_width (f j) (T j) (ht j)) (hgood j)
  let C (j:Fin m):CommonTree N k (Fin (H+1)→Bool):=(hex j).choose
  have hC (j:Fin m):CommonHeight (r*(4*r*s)) (C j):=(hex j).choose_spec.1
  have hcorr (j:Fin m):∀ G : Completion R,∀ i,commonEval G.val (C j) i=true↔childTrue (F j) (edges G.val) i:=(hex j).choose_spec.2
  refine ⟨R,hroot,fun j=>residualTree R (projectCommon (localDecode (f j) H) (C j)),
    fun j=>residualTree_height _ _ _ (projectCommon_height _ _ _ (hC j)),?_⟩
  intro G j
  rw [residualTree_eval,projectCommon_eval]
  exact localDecode_exact (f j) (T j) G.val p (I G.val) (hm j) (hh j) (hc G.val j) _ (hcorr j G)

#print axioms gate_layer_reduction
end
end PaperI.PMM
