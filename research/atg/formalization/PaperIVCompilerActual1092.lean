import PaperIVCompilerInitActual1092
import PaperIVCompilerCNFEmit1092

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVVerifier1088 PNP.TM PNP.Strings

def fullRawActual {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):SingleRun :=
  let A:=initTemplateActual tm x d T
  let B:=stepTemplateActual (B:=verifierB x d T) tm
  let F:=rawFields (u n) (u (verifierB x d T))
  let C:=repeatRaw (u d) (F.map (fun _=>())) A.result B.result (u T)
  let s:=tokenScan (.state (u n)) (u (n+verifierB x d T+5)) F
  let o:=lookup s.value C.result.outs
  ⟨⟨C.result.count,C.result.rows,o.value⟩,
    A.ticks+B.ticks+C.ticks+s.ticks+o.ticks+fieldListCost (u n) (u (verifierB x d T))⟩

theorem rawFields_count (n B:Nat):
    (rawFields (u n) (u B)).map (fun _=>())=u (fields n B).length := by
  rw [rawFields_exact,List.map_map]
  simp [u,Function.comp_def]

theorem fullRawActual_exact {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):
    (fullRawActual tm x d T).result=rawSingle (verifierCompiled tm x d T) := by
  have h : (tokenScan (.state (u n)) (u (n+verifierB x d T+5)) (rawFields (u n) (u (verifierB x d T)))).value=
      (fieldScan (.state ⟨n,by omega⟩) (u (n+verifierB x d T+5)) (fields n (verifierB x d T))).value := by
    rw [rawFields_exact,fieldScan_exact]
    exact tokenScan_exact (.state ⟨n,by omega⟩) _ _
  simp only [fullRawActual,initTemplateActual_exact,stepTemplateActual_exact,rawFields_count,h]
  simpa only [fullRaw,initTemplate_exact,stepTemplate_exact] using fullRaw_exact tm x d T

def extraTemplateBudget (n B F:Nat):Nat :=
  300*(n+B+4)^2+20*(n+1)^2+F*(1+(4*n+1)*20*(n+B+6))

theorem fullRawActual_cost {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):
    let B:=verifierB x d T
    let F:=(fields n B).length
    let N:=compilerBound tm x d T
    (fullRawActual tm x d T).ticks≤
      compileBudget n x.length d T F B N+extraTemplateBudget n B F := by
  dsimp
  let B:=verifierB x d T
  let F:=(fields n B).length
  let N:=compilerBound tm x d T
  have hN : N=d+F+8*F+(T+1)*(4*F*(12+40*n)):=rfl
  have hD:d≤N:=by rw [hN];omega
  have hF:F≤N:=by rw [hN];omega
  have h8:8*F≤N:=by rw [hN];omega
  have hS:4*(F*(12+40*n))≤N:=by rw [hN,Nat.add_mul,Nat.one_mul,←Nat.mul_assoc]; omega
  have hi:=initTemplateActual_cost tm x d T N hD h8
  change (initTemplateActual tm x d T).ticks ≤ initBudget n x.length d F N+100*(n+B+4)^2 at hi
  have hs0:=stepTemplateActual_cost (B:=B) tm N hF hS
  have hs : (stepTemplateActual (B:=B) tm).ticks≤
      stepBudget n B F N + F*(1+(4*n+1)*20*(n+B+6))+100*(n+B+4)^2+20*(n+1)^2 := by
    apply hs0.trans
    change 1+F*(1+(4*n+1)*20*(n+B+6)+(12+40*n)*(2+F*(n+B+6))+1)+
      (1+(F*(12+40*n))*(200*(N+1)^3)+F*(100*(N+1)^3+1))+
      100*(n+B+4)^2+20*(n+1)^2≤_
    unfold stepBudget
    simp [Nat.mul_add]
    omega
  have hr:=verifierRaw_cost tm x d T
  have hf:=tokenScan_cost (.state (u n)) (u (n+B+5)) (rawFields (u n) (u B))
  have hfield:=fieldListCost_bound n B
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
  have hp:(argTokens C.out).length=F:=by simp [argTokens];rfl
  rw [hp] at hl
  have hx:(tokenScan (.state (u n)) (u (n+B+5)) (rawFields (u n) (u B))).value=
      u ((fields n B).idxOf (.state ⟨n,by omega⟩)):=by rw [rawFields_exact];exact tokenScan_exact (.state ⟨n,by omega⟩) _ _
  have hlen:(rawFields (u n) (u B)).length=F:=by simp [rawFields_exact];rfl
  rw [hlen] at hf
  simp only [show ∀ x:Nat,(u x).length=x from fun x=>by simp [u]] at hf
  rw [show n+B+5+1=n+B+6 from by omega] at hf
  simp only [fullRawActual,initTemplateActual_exact,stepTemplateActual_exact,rawFields_count]
  have hrep:(repeatRaw (u d) (u F) (rawFamily (initFamily tm x d T)) (rawFamily (stepFamily (B:=B) tm)) (u T)).ticks≤1+T*(60*(N+1)^3+1):=hr
  have hex : (repeatRaw (u d) (u F) (rawFamily (initFamily tm x d T)) (rawFamily (stepFamily (B:=B) tm)) (u T)).result=rawFamily C := by
    rw [repeatRaw_exact,repeat_verifier_family]
  change (initTemplateActual tm x d T).ticks+(stepTemplateActual (B:=B) tm).ticks+
    (repeatRaw (u d) (u F) (rawFamily (initFamily tm x d T)) (rawFamily (stepFamily (B:=B) tm)) (u T)).ticks+
    (tokenScan (.state (u n)) (u (n+B+5)) (rawFields (u n) (u B))).ticks+
    (lookup (tokenScan (.state (u n)) (u (n+B+5)) (rawFields (u n) (u B))).value
      (repeatRaw (u d) (u F) (rawFamily (initFamily tm x d T)) (rawFamily (stepFamily (B:=B) tm)) (u T)).result.outs).ticks+
    fieldListCost (u n) (u B)≤_
  rw [hex,hx]
  simp only [rawFamily]
  have ha:=Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add hi hs) hrep) hf) hl) hfield
  change _≤compileBudget n x.length d T F B N+extraTemplateBudget n B F
  apply ha.trans
  unfold compileBudget extraTemplateBudget
  omega

end ATG.PaperIVCompiler1090
