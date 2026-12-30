import LocalMap2990
namespace A2982
open PNP.TM PaperI.Native PaperI.ConventionalTrack
open A2958
set_option maxHeartbeats 400000
theorem action_exact (C:Code)(s:Fin (C.q+2))(m:Mem)(o c:Carry)(j:Fin 6)(p:Fin 4)(tag:Fin 6)(a:Symbol):
    mapRow (stateEquiv C.q) (fullAction C s m o c j p tag a)=
      action C (s,m,o,c,j,p,tag) a:=by
  unfold fullAction action
  dsimp only
  by_cases h0:tag=0
  · rw [if_pos h0,if_pos h0]
    by_cases hs:s.val≥C.q
    · rw [if_pos hs,if_pos hs];rfl
    · rw [if_neg hs,if_neg hs]
      by_cases hp:p=3
      · rw [if_pos hp,if_pos hp];exact map_running _ _ _ _ _ _ _ _ _
      · rw [if_neg hp,if_neg hp,read_transition,read_map]
  · rw [if_neg h0,if_neg h0]
    by_cases h1:tag=1
    · rw [if_pos h1,if_pos h1]
      by_cases hp:p=3
      · rw [if_pos hp,if_pos hp];exact map_running _ _ _ _ _ _ _ _ _
      · rw [if_neg hp,if_neg hp,back_transition,back_map]
    · rw [if_neg h1,if_neg h1]
      by_cases h2:tag=2
      · rw [if_pos h2,if_pos h2];exact map_running _ _ _ _ _ _ _ _ _
      · rw [if_neg h2,if_neg h2]
        by_cases h3:tag=3
        · rw [if_pos h3,if_pos h3]
          by_cases hp:p=3
          · rw [if_pos hp,if_pos hp];exact map_running _ _ _ _ _ _ _ _ _
          · rw [if_neg hp,if_neg hp,fwd_transition,fwd_map]
        · rw [if_neg h3,if_neg h3]
          by_cases h4:tag=4
          · rw [if_pos h4,if_pos h4]
            by_cases hp:p=3
            · rw [if_pos hp,if_pos hp];exact map_running _ _ _ _ _ _ _ _ _
            · rw [if_neg hp,if_neg hp,back_transition,back_map]
          · rw [if_neg h4,if_neg h4];exact map_running _ _ _ _ _ _ _ _ _

theorem radix_machine_exact (C:Code):
    radixMachine C=relabel (stateEquiv C.q) (fullMachine C):=by
  apply (show ∀ (a b:TM (StateCount C.q)),a.transition=b.transition→a.start=b.start→a=b from by
    intro a b h1 h2;cases a;cases b;cases h1;cases h2;rfl)
  · funext q a
    generalize hz:(fullDigits C.q).symm q=z
    obtain ⟨s,m,o,c,j,p,tag⟩:=z
    have hq:q=atState s m o c j p tag:=by
      rw [←(fullDigits C.q).apply_symm_apply q,hz];rfl
    rw [hq]
    simp only [radixMachine,atState,Equiv.symm_apply_apply]
    have he:(stateEquiv C.q).symm (fullDigits C.q (s,m,o,c,j,p,tag))=fullState s m o c j p tag:=by
      simp [stateEquiv,fullState] <;> exact fullDigits_roundtrip _ _
    change action C (s,m,o,c,j,p,tag) a = mapRow (stateEquiv C.q) ((fullMachine C).transition ((stateEquiv C.q).symm (fullDigits C.q (s,m,o,c,j,p,tag))) a)
    rw [he,full_transition,action_exact]
  · exact (stateEquiv_at _ _ _ _ _ _ _).symm

#print axioms action_exact
#print axioms radix_machine_exact
end A2982
