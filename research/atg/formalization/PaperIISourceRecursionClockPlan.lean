import PaperIISourceRecursionPlan
import PaperIISourceRecursionInit
set_option maxHeartbeats 500000
namespace ATG.PaperII.SourceRecursionClockPlan
open PaperI.Native PCMKernelClosure PCMSearchTwin
open PCMNormalizeSearch (baseRun TotalRaw)
open PCMSearchBuffer (srun)
open PCMCutoff (iter iter_add)
open SourceNativeEnv SourceRecursionPlan
open ATG.GrammarVPVSorted ATG.GrammarVPVSchemes ATG.GrammarVPVAxiomSchemas
noncomputable section

theorem base_eq_srun (P:Spec)(F:Word)(T n:Nat):baseRun P F T n=srun P F T n:=by
  rw [PCMTotalSerial.base_eq]
  unfold srun
  rw [PCMTotalSerial.iter_eq]

theorem srun_frozen (P:Spec)(F:Word)(L t u:Nat)(h:P.q≤(srun P F L t).state):
    srun P F L (t+u)=srun P F L t:=by
  rw [←base_eq_srun,←base_eq_srun]
  apply PCMTotalSerial.base_frozen
  simpa only [base_eq_srun] using h

theorem uniform_capacity {k:Nat}{arg:Fin k→Ty}(g:Op k arg .str)(h:Op (k+2) (StepCtx arg) .str)
    (t:Base (prepend arg))(hg:UniformOp g)(hh:UniformOp h):
    ∃ P Q:Spec,∃ d:Nat,0<d ∧ PCMTwoClockWrapper.swap d=false ∧ ∀ (n:Nat)(x:Env arg),
      let X:=external n x
      let L:=(X.length+2)^d
      (srun P X L (L-1)).state=P.q ∧
      (srun P X L (L-1)).output=recState g h t x 0 ∧
      (∀ i≤n,(recState g h t x i).length+1≤L) ∧
      ∀ i<n,∃ u<L,(srun Q (recState g h t x i) L u).state=Q.q ∧
        (srun Q (recState g h t x i) L u).output=recState g h t x (i+1):=by
  obtain ⟨f,j,hf,hj,ef,ej⟩:=compilePieces g h t hg hh
  obtain ⟨P,a,ha,hP⟩:=PCMPairTransforms.field_total f hf
  obtain ⟨Q,c,hc,hQ⟩:=PCMPairTransforms.field_total j hj
  let e:=max g.exponent t.op.exponent+3
  let d:=2*(max (max a e) (e*c))+1
  refine ⟨P,Q,d,by dsimp [d];omega,?_,?_⟩
  · simp [PCMTwoClockWrapper.swap,d]
  ·
    intro n x X L
    let b:=X.length+2
    have hb:1<b:=by dsimp [b];omega
    have hda:a<d:=by dsimp [d];omega
    have hde:e<d:=by dsimp [d];omega
    have hdc:e*c<d:=by dsimp [d];omega
    have hPA:b^a<L:=Nat.pow_lt_pow_right hb hda
    obtain ⟨u,hu,hs,ho⟩:=hP X L (Nat.le_of_lt hPA)
    rw [base_eq_srun] at hs ho
    have hu':u≤L-1:=by change u≤b^a at hu;omega
    have he:srun P X L (L-1)=srun P X L u:=by
      rw [show L-1=u+((L-1)-u) by omega,srun_frozen _ _ _ _ _ (by rw [hs])]
    rw [ef n x] at ho
    refine ⟨he ▸ hs,he ▸ ho,?_,?_⟩
    · intro i hi
      have hlen:=recState_bound g h t x n i hi
      change (recState g h t x i).length+2≤b^e at hlen
      have hp:b^e<L:=Nat.pow_lt_pow_right hb hde
      omega
    · intro i hi
      have hlen:=recState_bound g h t x n i (by omega)
      change (recState g h t x i).length+2≤b^e at hlen
      have hp:((recState g h t x i).length+2)^c<L:=by
        apply lt_of_le_of_lt (Nat.pow_le_pow_left hlen c)
        rw [←Nat.pow_mul]
        exact Nat.pow_lt_pow_right hb hdc
      obtain ⟨w,hw,hs',ho'⟩:=hQ (recState g h t x i) L (Nat.le_of_lt hp)
      rw [base_eq_srun] at hs' ho'
      rw [ej] at ho'
      exact ⟨w,hw.trans_lt hp,hs',ho'⟩

#print axioms base_eq_srun
#print axioms srun_frozen
#print axioms uniform_capacity
end
end ATG.PaperII.SourceRecursionClockPlan
