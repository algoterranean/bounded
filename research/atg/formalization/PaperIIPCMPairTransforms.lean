import PaperIIPCMPairLookahead

/-! Ordinary genuine total native header/field transformations of a
WRep source. Each starts from the true blank source origin and holds
the actual pending source symbol, including its final marker. -/
namespace ATG.PaperII.PCMPairTransforms
open PaperI.Native PCMSearchTwin PCMKernelClosure
open PCMNormalizeSearch (TotalRaw baseRun)

def header (w : Word) : Word := List.replicate w.length true++[false]

theorem transform (f : Word→Word) (M : Bool) (hf:TotalRaw (fun F=>mark (f F))) :
    TotalRaw (fun F=>if M then header (f F) else f F) := by
  obtain ⟨P,d,hd,hP⟩:=hf
  refine ⟨PCMPairLookahead.spec P M,d+1,by omega,?_⟩
  intro F T hT
  let b:=F.length+2
  let L:=b^d
  have hb:2≤b:=by dsimp [b];omega
  have hpow:b^(d+1)=L*b:=by rw [Nat.pow_succ]
  have hL:1≤L:=by dsimp [L];exact Nat.pow_pos (by omega)
  have hmul:2*L≤b^(d+1):=by rw [hpow,Nat.mul_comm 2];exact Nat.mul_le_mul_left _ hb
  have hT':L≤T:=by change b^(d+1)≤T at hT;omega
  obtain ⟨t,ht,hs,ho⟩:=hP F T hT'
  obtain ⟨u,hu,hstate,hout⟩:=PCMPairLookahead.delayedTerminal P M F T t (f F) hs ho
  change t≤L at ht
  refine ⟨u,?_,hstate,hout⟩
  change u≤b^(d+1)
  omega

theorem header_total (f : Word→Word) (hf:WRep f) :
    TotalRaw (fun F=>header (f F)) := by
  exact transform f true (PCMNormalizeSearch.normalize_WRep hf)

theorem field_total (f : Word→Word) (hf:WRep f) : TotalRaw f := by
  exact transform f false (PCMNormalizeSearch.normalize_WRep hf)

#print axioms transform
#print axioms header_total
#print axioms field_total
end ATG.PaperII.PCMPairTransforms
