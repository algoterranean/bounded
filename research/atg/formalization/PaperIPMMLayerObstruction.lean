import PaperIPMMLayerReduction

/-! At the final reduced layer, preserving a fixed live input and all
outputs suffices for the exact missed-layer PMM contradiction. No need
to keep a fixed output endpoint under the restriction. -/
namespace PaperI.PMM
open scoped Classical
noncomputable section
set_option maxHeartbeats 1400000
variable {N k l r s : Nat}

theorem residual_endpoint_obstruction (R : Restriction N k l) (root : Fin N)
    (hr:root∈R.live 0) (T : Fin N→QueryTree l k) (hN:2≤l) (d : Nat) (hd:d<k)
    (ht:∀ j,HeightLE d (T j)) :
    ¬∀ G : Completion R,∀ j,evaluate (residualGraph R G) (T j)=true↔Endpoint G.val root j := by
  intro hc
  let a : Fin l:=(freeName R 0).symm ⟨root,hr⟩
  let b : Fin l:=a
  let j : Fin N:=(freeName R (Fin.last k) b).val
  have hroot : (freeName R 0 a).val=root:=by simp [a]
  let H : Graph l k:=fun _=>Equiv.refl _
  have he : Endpoint H a b := by
    have hf : ∀ n≤k,frame H n=Equiv.refl _ := by
      intro n hn
      induction n with
      | zero=>rfl
      | succ n ih=>
        have hi:n<k:=by omega
        rw [←show (⟨n,hi⟩ : Fin k).val=n by rfl,frame_step]
        simp [H,ih (by omega)]
    unfold Endpoint
    rw [hf k le_rfl]
    rfl
  apply endpoint_height_lower H (T j) a b hN he d hd (ht j)
  intro G
  let G':Completion R:=(completionGraphEquiv R).symm G
  have hg:residualGraph R G'=G:=(completionGraphEquiv R).apply_symm_apply G
  have hh:=hc G' j
  rw [hg,←hroot] at hh
  exact hh.trans (by have h:=residual_endpoint R G' a b;rw [hg] at h;exact h)

theorem final_layer_obstruction (root : Fin N) (a : Fin N→Nat) (sign : Fin N→Bool)
    (T : ∀ j,Fin (a j)→QueryTree N k) (ht:∀ j i,HeightLE r (T j i))
    (hl:2≤l) (hs:s≤l) (hN:l≤N) (hroom:2*(r*s)*(r*s)≤l)
    (hscale:N*scaleNumerator k N l r s<(N+1-s)^s) (hd:r*(4*r*s)<k) :
    ¬∀ G : Graph N k,∀ j,parentValue a sign T G j↔Endpoint G root j := by
  intro hc
  obtain ⟨R,hroot,U,hU,hcorr⟩:=actual_layer_reduction root a sign T ht (by omega : 0<l) hs hN hroom hscale
  exact residual_endpoint_obstruction R root hroot U hl _ hd hU (fun G j=>(hcorr G j).trans (hc G.val j))

#print axioms residual_endpoint_obstruction
#print axioms final_layer_obstruction
end
end PaperI.PMM
