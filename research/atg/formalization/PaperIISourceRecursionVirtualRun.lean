import PaperIISourceRecursionShift
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.SourceRecursionVirtualRun
open PaperI.Native SourceRecursionShift
open PCMSearchBuffer (srun)
open PCMClockSplice (Good zeroTape zero_good read_good)
open SourceVirtualInput (inputTape originTape input_length origin_length input_good origin_good)
open SourceVirtualWhole (source_inv)
open PCMCutoff (iter iter_add)
open PCMSimulatedPrefix (H D)

def vr (P:Search) (M:Bool) (F G:Word) (L ext n:Nat):Config:=
  iter (step .decision (some (PCMDecisionFull.code (spec P M))) G) (startCfg M L ext F) n

theorem virtual_run (P:Search) (M:Bool) (F G:Word) (L ext t:Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t<L):
    vr P M F G L ext (t+1)=lift M L F ext (srun P F L t) := by
  induction t with
  | zero=>exact start_step P M F G L ext he
  | succ t ih=>
    obtain ⟨s,h,k,l,A,B,out,hcfg,hbuf,hlen,hA,hB⟩:=PCMSearchBuffer.exact_buffer P F L t (by omega)
    have hin:(srun P F L t).inputHead≤F.length+1:=(source_inv P F L t).2.1
    rw [hcfg] at hin
    change h≤F.length+1 at hin
    change step .decision (some (PCMDecisionFull.code (spec P M))) G (vr P M F G L ext (t+1))=
      lift M L F ext (step .search (some (PCMSearchTwin.code P)) F (srun P F L t))
    rw [ih (by omega),hcfg]
    by_cases hs:s<P.q
    · exact shifted_step _ _ _ _ _ _ _ _ _ _ _ _ _ hs he hin hL (read_good _ _ hA) (read_good _ _ hB) (by omega)
    · have hF:(PCMSearchTwin.code P).q≤(PCMSearchTwin.cfg L s h k l A B out).state:=Nat.le_of_not_gt hs
      have hG:(PCMDecisionFull.code (spec P M)).q≤(lift M L F ext (PCMSearchTwin.cfg L s h k l A B out)).state:=by
        rw [lift_cfg]
        cases M <;> simp [physicalCfg,spec,PCMDecisionFull.code,PCMDecisionFull.cfg] <;> omega
      rw [terminal_frozen hF,terminal_frozen hG]

/-- Exact capacity shape required by the existing genuine five-sector
simulator, with no source transition or result as a premise. -/
def Shape (L ext:Nat) (c:Config):Prop :=
  ∃ s k l m n p A B C E X,
    c=PCMDecisionFull.cfg s ext k l m n p A B C E X ∧
    k≤L ∧ l≤L ∧ m≤L ∧ n≤L ∧ p≤L ∧
    A.length=L+1 ∧ B.length=L+1 ∧ C.length=L+1 ∧ E.length=L+1 ∧ X.length=L+1 ∧
    Good A ∧ Good B ∧ Good C ∧ Good E ∧ Good X

theorem shape_heads (L ext:Nat) (c:Config) (h:Shape L ext c) (i:Nat) (hi:i<5):H c i≤L := by
  obtain ⟨s,k,l,m,n,p,A,B,C,E,X,rfl,hk,hl,hm,hn,hp,_⟩:=h
  have hc:i=0∨i=1∨i=2∨i=3∨i=4:=by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl <;> assumption

theorem shape_input (L ext:Nat) (c:Config) (h:Shape L ext c):c.inputHead=ext := by
  obtain ⟨s,k,l,m,n,p,A,B,C,E,X,rfl,_⟩:=h
  rfl

theorem start_shape (M:Bool) (F:Word) (L ext:Nat) (hL:F.length+1≤L):
    Shape L ext (startCfg M L ext F) := by
  cases M
  · exact ⟨0,0,0,0,0,0,zeroTape L,zeroTape L,inputTape L F,originTape L,inputTape L [],
      rfl,by omega,by omega,by omega,by omega,by omega,by simp [zeroTape],by simp [zeroTape],
      input_length _ _ (by omega),origin_length _,input_length _ _ (by simp),
      zero_good _,zero_good _,input_good _ _,origin_good _,input_good _ _⟩
  · exact ⟨0,0,0,0,0,0,zeroTape L,zeroTape L,inputTape L [],originTape L,inputTape L F,
      rfl,by omega,by omega,by omega,by omega,by omega,by simp [zeroTape],by simp [zeroTape],
      input_length _ _ (by simp),origin_length _,input_length _ _ (by omega),
      zero_good _,zero_good _,input_good _ _,origin_good _,input_good _ _⟩

theorem lift_shape (P:Search) (M:Bool) (F:Word) (L ext t:Nat)
    (hL:F.length+1≤L) (ht:t<L):
    Shape L ext (lift M L F ext (srun P F L t)) := by
  obtain ⟨s,h,k,l,A,B,out,hcfg,_,hlen,hA,hB⟩:=PCMSearchBuffer.exact_buffer P F L t (by omega)
  have hv:=source_inv P F L t
  rw [hcfg] at hv
  have hk:k≤t:=hv.2.2.2.1 _ (by simp [PCMSearchTwin.cfg])
  have hl:l≤t:=hv.2.2.2.1 _ (by simp [PCMSearchTwin.cfg])
  have hAl:A.length=L+1:=(hv.2.2.2.2.2.1 _ (by simp [PCMSearchTwin.cfg])).1
  have hBl:B.length=L+1:=(hv.2.2.2.2.2.1 _ (by simp [PCMSearchTwin.cfg])).1
  have hh:h≤F.length+1:=hv.2.1
  rw [hcfg,lift_cfg]
  cases M
  · exact ⟨s+1,k,l,h,h,out.length+1,A,B,inputTape L F,originTape L,inputTape L out,rfl,
      by omega,by omega,by omega,by omega,by omega,hAl,hBl,input_length _ _ (by omega),
      origin_length _,input_length _ _ (by omega),hA,hB,input_good _ _,origin_good _,input_good _ _⟩
  · exact ⟨s+1,k,l,out.length+1,h,h,A,B,inputTape L out,originTape L,inputTape L F,rfl,
      by omega,by omega,by omega,by omega,by omega,hAl,hBl,input_length _ _ (by omega),
      origin_length _,input_length _ _ (by omega),hA,hB,input_good _ _,origin_good _,input_good _ _⟩

theorem virtual_shape (P:Search) (M:Bool) (F G:Word) (L ext n:Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (hn:n≤L):
    Shape L ext (vr P M F G L ext n) := by
  cases n with
  | zero=>exact start_shape _ _ _ _ hL
  | succ n=>rw [virtual_run _ _ _ _ _ _ _ hL he (by omega)];exact lift_shape _ _ _ _ _ _ hL (by omega)

theorem virtual_output (P:Search) (M:Bool) (F G:Word) (L ext t:Nat)
    (hL:F.length+1≤L) (he:ext≤G.length+1) (ht:t<L):
    let v:=srun P F L t
    let c:=vr P M F G L ext (t+1)
    c.state=v.state+1 ∧ c.inputHead=ext ∧
    c.workCells.getD (if M then 2 else 4) []=inputTape L v.output ∧
    c.workCells.getD (if M then 4 else 2) []=inputTape L F ∧
    c.workCells.getD 3 []=originTape L := by
  dsimp only
  rw [virtual_run _ _ _ _ _ _ _ hL he ht]
  cases M <;> exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end ATG.PaperII.SourceRecursionVirtualRun

#print axioms ATG.PaperII.SourceRecursionVirtualRun.virtual_run
#print axioms ATG.PaperII.SourceRecursionVirtualRun.shape_heads
#print axioms ATG.PaperII.SourceRecursionVirtualRun.shape_input
#print axioms ATG.PaperII.SourceRecursionVirtualRun.start_shape
#print axioms ATG.PaperII.SourceRecursionVirtualRun.lift_shape
#print axioms ATG.PaperII.SourceRecursionVirtualRun.virtual_shape
#print axioms ATG.PaperII.SourceRecursionVirtualRun.virtual_output
