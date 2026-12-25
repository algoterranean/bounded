import PaperIIPCMCompositionRelink
import PaperIIPCMRemaining1050

/-! Ordinary actual word composition: two normalized logical-output
sources, a sufficient fixed polynomial physical horizon, and the
single verified generated-input pipeline. -/
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000
namespace ATG.PaperII.PCMWordCompFull
open PaperI.Native PCMKernelClosure PCMClocked
open PCMNormalizeSearch (TotalRaw baseRun)
open PCMTotalSerial (base_eq base_frozen)
open PCMCutoff (iter iter_chain iter_add)
open PCMCompositionRelink (stages)

theorem physicalBound (b d n m : Nat) (hb:2≤b) (hn:n≤b^d) (hm:m≤b^d) :
    let L:=b^d
    let T:=b^(2*d+16)
    PCMFiveSector.offset 0 L 5≤T ∧
      PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+
      (20*L+56)+n*(40*L+152)+8*L+2*m+25≤T := by
  intro L T
  let T0:=b^(2*d+13)
  obtain ⟨hc,hbnd⟩:=PCMFullClockWrapper.wrapper_bound b d hb
  change PCMFiveSector.offset 0 L 5≤T0 at hc
  change PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1≤T0 at hbnd
  have hmul:n*(40*L+152)≤L*(40*L+152):=Nat.mul_le_mul_right _ hn
  have h6:8*T0≤T:=by
    have hpow:T=T0*b^3:=by
      change b^(2*d+16)=b^(2*d+13)*b^3
      rw [show 2*d+16=(2*d+13)+3 by omega]
      exact Nat.pow_add _ _ _
    rw [hpow,Nat.mul_comm 8]
    exact Nat.mul_le_mul_left _ ((show 8≤2^3 by decide).trans (Nat.pow_le_pow_left hb 3))
  unfold PCMFiveSector.offset at hc
  exact ⟨by unfold PCMFiveSector.offset;omega,by omega⟩

theorem totalComp (f g : Word→Word) (hf:TotalRaw f) (hg:TotalRaw g) :
    TotalRaw (fun X=>mark (g (f X))) := by
  obtain ⟨P,a,ha,hP⟩:=hf
  obtain ⟨Q,c,hc,hQ⟩:=hg
  let d:=a+(a+2)*c+3
  let R:=PCMNativePhaseList.spec (stages P Q d)
  refine ⟨R,2*d+16,by omega,?_⟩
  intro X T hT
  let b:=X.length+2
  let L:=b^d
  have hb:2≤b:=by dsimp [b];omega
  have hL1: b^a+1≤L:=by
    have hn:b^(a+1)≤L:=Nat.pow_le_pow_right (by omega) (by dsimp [d];omega)
    have hmul:2*b^a≤b^(a+1):=by rw [Nat.pow_succ,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ hb
    have hp:0<b^a:=Nat.pow_pos (by omega)
    omega
  obtain ⟨t,ht,hs,ho⟩:=hP X L (by change b^a≤L;omega)
  change t≤b^a at ht
  have htL:t≤L-1:=by omega
  have hfL:(f X).length≤t:=by
    obtain ⟨s,h,k,l,A,B,out,he,_,hLen,_,_⟩:=PCMSearchBuffer.exact_buffer P X L t (by omega)
    have he':baseRun P X L t=PCMSearchBuffer.srun P X L t:=by rw [base_eq];unfold PCMSearchBuffer.srun;rw [PCMTotalSerial.iter_eq]
    rw [he',he] at ho
    change out=f X at ho
    rwa [ho] at hLen
  have hpow:b^(a+2)=b^a*b^2:=by rw [Nat.pow_add]
  have hb2:4≤b^2:=(show 4≤2^2 by decide).trans (Nat.pow_le_pow_left hb 2)
  have hlen:(f X).length+2≤b^(a+2):=by
    rw [hpow]
    have hmul:4*b^a≤b^a*b^2:=by rw [Nat.mul_comm 4];exact Nat.mul_le_mul_left _ hb2
    have hp:0<b^a:=Nat.pow_pos (by omega)
    omega
  have hgb:((f X).length+2)^c≤L:=by
    calc
      _≤(b^(a+2))^c:=Nat.pow_le_pow_left hlen _
      _=b^((a+2)*c):=(Nat.pow_mul _ _ _).symm
      _≤L:=Nat.pow_le_pow_right (by omega) (by dsimp [d];omega)
  obtain ⟨n,hn,hns,hno⟩:=hQ (f X) L hgb
  have hnL:n≤L:=hn.trans hgb
  have hpEq:∀ p F t,baseRun p F L t=PCMSearchBuffer.srun p F L t:=by
    intro p F t;rw [base_eq];unfold PCMSearchBuffer.srun;rw [PCMTotalSerial.iter_eq]
  have hfr:=base_frozen P X L t (L-1-t) (by rw [hs])
  rw [show t+(L-1-t)=L-1 by omega] at hfr
  have hPState:(PCMSearchBuffer.srun P X L (L-1)).state=P.q:=by rw [←hpEq,hfr,hs]
  have hPOut:(PCMSearchBuffer.srun P X L (L-1)).output=f X:=by rw [←hpEq,hfr,ho]
  have hQState:(PCMSearchBuffer.srun Q (f X) L n).state=Q.q:=by rwa [←hpEq]
  have hQOut:(PCMSearchBuffer.srun Q (f X) L n).output=g (f X):=by rwa [←hpEq]
  have hY:(g (f X)).length≤L:=by
    obtain ⟨s,h,k,l,A,B,out,he,_,hLen,_,_⟩:=PCMSearchBuffer.exact_buffer Q (f X) L n hnL
    rw [he] at hQOut
    change out=g (f X) at hQOut
    rw [hQOut] at hLen
    exact hLen.trans hnL
  obtain ⟨hcap,hbound⟩:=physicalBound b d n (g (f X)).length hb hnL hY
  obtain ⟨u,z,hu,hr,hs',ho'⟩:=PCMCompositionRelink.actualPipeline P Q d X (f X) (g (f X)) T n (hcap.trans hT)
    hPState hPOut hQState hQOut hnL
  change u≤PCMPolynomialClock.elapsed b d+(15*L+31)+(10*L+31)+L*(40*L+152)+1+
        (20*L+56)+n*(40*L+152)+8*L+2*(g (f X)).length+25 at hu
  refine ⟨u,hu.trans hbound,?_,?_⟩
  · rw [base_eq,←PCMTotalSerial.iter_eq,hr];exact hs'
  · rw [base_eq,←PCMTotalSerial.iter_eq,hr];exact ho'

theorem wordComp (f g : Word→Word) (hf:WRep f) (hg:WRep g) :
    WRep (fun X=>f (g X)) :=
  PCMTotalSerial.to_WRep _ (totalComp g f (PCMPairTransforms.field_total g hg) (PCMPairTransforms.field_total f hf))

#print axioms totalComp
#print axioms wordComp
end ATG.PaperII.PCMWordCompFull
