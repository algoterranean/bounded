import PaperIVCompilerSerialize1091

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open ATG.PaperIVVerifier1088 PNP.TM PNP.Strings

def initBudget (n L d F N:Nat):Nat :=
  1+F*(2*n+2*L+d+8)+(1+2*F*(200*(N+1)^3)+F*(100*(N+1)^3+1))+2*L+3
def stepBudget (n B F N:Nat):Nat :=
  1+F*((12+40*n)*(2+F*(n+B+6))+1)+
    (1+(F*(12+40*n))*(200*(N+1)^3)+F*(100*(N+1)^3+1))
def compileBudget (n L d T F B N:Nat):Nat :=
  initBudget n L d F N+stepBudget n B F N+(1+T*(60*(N+1)^3+1))+
    (1+F*(n+B+6))+(F+1)*(d+N+1)
def serializeBudget (d N:Nat):Nat :=
  1+(3*N+1)*((d+N+6)+2+(d+N+6)*((d+N+6)+2))+2*d+2*N+6

theorem fullRaw_cost {n:Nat} (tm:TM n) (x:BitString) (d T:Nat) :
    let B:=verifierB x d T
    let F:=(fields n B).length
    let N:=compilerBound tm x d T
    (fullRaw tm x d T).ticks≤compileBudget n x.length d T F B N := by
  dsimp
  let B:=verifierB x d T
  let F:=(fields n B).length
  let N:=compilerBound tm x d T
  have hN : N=d+F+8*F+(T+1)*(4*F*(12+40*n)):=rfl
  have hD:d≤N:=by rw [hN];omega
  have hF:F≤N:=by rw [hN];omega
  have h8:8*F≤N:=by rw [hN];omega
  have hS:4*(F*(12+40*n))≤N:=by rw [hN,Nat.add_mul,Nat.one_mul,←Nat.mul_assoc]; omega
  have hi:=initTemplate_cost tm x d T N hD h8
  have hs:=stepTemplate_cost (B:=B) tm N hF hS
  have hr:=verifierRaw_cost tm x d T
  have hf:=fieldScan_cost (.state (n:=n) (B:=B) ⟨n,by omega⟩) (u (n+B+5)) (fields n B)
  have hg : (iterateFamily tm x d T T).gates≤N := by
    have h:=iterate_family_size tm x d T T
    change (iterateFamily tm x d T T).gates≤8*F+T*(4*F*(12+40*n)) at h
    rw [hN,Nat.add_mul,Nat.one_mul]
    omega
  let C:=iterateFamily tm x d T T
  have hu : ∀ a∈argTokens C.out,a.length≤d+N := by
    intro a ha
    obtain ⟨i,rfl⟩:=List.mem_ofFn.mp ha
    have h:=outputCode_bound (C.out i)
    simp [u]
    change C.gates≤N at hg
    omega
  have hl:=lookup_cost (u ((fields n B).idxOf (.state ⟨n,by omega⟩))) (argTokens C.out) (d+N) hu
  simp only [argTokens,List.length_ofFn] at hl
  change (lookup (u ((fields n B).idxOf (.state ⟨n,by omega⟩))) (argTokens C.out)).ticks≤(F+1)*(d+N+1) at hl
  simp only [fullRaw,initTemplate_exact,stepTemplate_exact]
  have hrep:(repeatRaw (u d) (u F) (rawFamily (initFamily tm x d T)) (rawFamily (stepFamily (B:=B) tm)) (u T)).ticks≤1+T*(60*(N+1)^3+1):=hr
  have hex : (repeatRaw (u d) (u F) (rawFamily (initFamily tm x d T)) (rawFamily (stepFamily (B:=B) tm)) (u T)).result=rawFamily C := by
    rw [repeatRaw_exact,repeat_verifier_family]
  change (initTemplate tm x d T).ticks+(stepTemplate (B:=B) tm).ticks+
    (repeatRaw (u d) (u F) (rawFamily (initFamily tm x d T)) (rawFamily (stepFamily (B:=B) tm)) (u T)).ticks+
    (fieldScan (.state ⟨n,by omega⟩) (u (n+B+5)) (fields n B)).ticks+
    (lookup (fieldScan (.state ⟨n,by omega⟩) (u (n+B+5)) (fields n B)).value
      (repeatRaw (u d) (u F) (rawFamily (initFamily tm x d T)) (rawFamily (stepFamily (B:=B) tm)) (u T)).result.outs).ticks≤_
  rw [hex,fieldScan_exact]
  simp only [rawFamily]
  change (fieldScan (.state ⟨n,by omega⟩) (u (n+B+5)) (fields n B)).ticks≤1+F*((u (n+B+5)).length+1) at hf
  simp only [u,List.length_replicate] at hf
  exact Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi hs) hrep) hf) hl

theorem emitVerifierInput_cost {n:Nat} (tm:TM n) (x:BitString) (d T:Nat) :
    let B:=verifierB x d T
    let F:=(fields n B).length
    let N:=compilerBound tm x d T
    (emitVerifierInput tm x d T).ticks≤compileBudget n x.length d T F B N+serializeBudget d N := by
  dsimp
  have hc:=fullRaw_cost tm x d T
  have hs:=serializeSingle_cost (verifierCompiled tm x d T)
  have h: (verifierCompiled tm x d T).gates≤compilerBound tm x d T:=by
    have hg:=iterate_family_size tm x d T T
    simp only [verifierCompiled,compilerBound, Nat.add_mul,Nat.one_mul] at *
    omega
  simp only [emitVerifierInput,fullRaw_exact]
  apply Nat.add_le_add hc
  apply hs.trans
  unfold serializeBudget
  gcongr

end ATG.PaperIVCompiler1090
