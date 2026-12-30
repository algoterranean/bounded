import Row2958
import Widen2950
import PhysicalResume2958
namespace A2958
open PNP.TM PNP.TM.Tape PNP.TM.SegmentScan
open PaperI.ConventionalTrack PaperI.ConventionalInit PaperI.Native A2942 A2934 A2950
open ATG.PaperII.FairProducer (iterate iterate_inv pad_iterate)
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 8000

def oldFor {A M:Nat} (_:TM M) (B:Nat) (x:Fin A) : Fin (total A B M) := oldIndex x

def rowCost (H:Nat):Nat := 48*(H+1)+12+(24*(H+1)+replaceTime 0+21)

theorem online_one (F:PaperI.Native.Bits) (C:Code)
    (hp:parseMarked .decision (ATG.PaperII.Loader.markedCode .decision C)=some C) (i H:Nat)
    (hH:i+1 ≤ H) (hF:F.length+1≤H) (ha:(growRun .decision C F i).state<C.q)
    (s:Fin (C.q+2)) (hs:s.val=(growRun .decision C F i).state)
    (input:Tape) (hte:TapeEquiv input (preparedTape F (growRun .decision C F i) H [] [])) :
    ∃ k,k≤rowCost H ∧ ∃ d:Fin (C.q+2),d.val=(growRun .decision C F (i+1)).state ∧
      ∃ output,steps (physicalCaller C) ⟨.running (oldFor extendGrid (C.q+2) (readyState C s)),input⟩ k=
       ⟨.running (oldFor extendGrid (C.q+2) (readyState C d)),output⟩ ∧
      TapeEquiv output (preparedTape F (growRun .decision C F (i+1)) (H+1) [] []) := by
  let c:=growRun .decision C F i
  let c':=widenConfig c
  have hi:=grow_inv .decision C F hp i
  have hg:=widen_native_grid F C i i H c hi
  have hprep:preparedTape F c' H [] []=preparedTape F c H [] []:=by
    simp only [preparedTape,c',hg]
  have hia:=grow_widen_inv F C hp i
  obtain ⟨d,hd,hr⟩:=dyn_row_start_growth (ATG.PaperII.Loader.markedCode .decision C)
    F C extendGrid (i+1) i H c' hp hia ha (by omega) (by omega) hF s hs [] []
  have hrun := steps_TapeEquiv (physicalCaller C) (.running (oldFor extendGrid (C.q+2) (readyState C s))) (show TapeEquiv input (preparedTape F c' H [] []) by rw [hprep]; exact hte) (48*(H+1)+12)
  simp only [physicalCaller,oldFor] at hrun
  rw [hr] at hrun
  let mid := (steps (physicalCaller C) ⟨.running (oldFor extendGrid (C.q+2) (readyState C s)),input⟩ (48*(H+1)+12)).tape
  have hm : steps (physicalCaller C) ⟨.running (oldFor extendGrid (C.q+2) (readyState C s)),input⟩ (48*(H+1)+12)=
       ⟨.running (growIndex (A:=Fintype.card (FullState C.q)) d extendGrid.start),mid⟩ := by
    have hms : (steps (physicalCaller C) ⟨.running (oldFor extendGrid (C.q+2) (readyState C s)),input⟩ (48*(H+1)+12)).state = .running (growIndex (A:=Fintype.card (FullState C.q)) d extendGrid.start) := hrun.1
    unfold mid
    cases hh:steps (physicalCaller C) ⟨.running (oldFor extendGrid (C.q+2) (readyState C s)),input⟩ (48*(H+1)+12)
    rw [hh] at hms
    simpa only [PNP.TM.Config.mk.injEq,and_true] using hms
  have hnext : PaperI.Native.step .decision (some C) F c'=growRun .decision C F (i+1):=rfl
  rw [hnext] at hrun
  have hne:nativeGrid F (growRun .decision C F (i+1)) H≠[]:=by simp [nativeGrid]
  obtain ⟨j,hj,output,hg,hout⟩:=physical_resume C d (nativeGrid F (growRun .decision C F (i+1)) H) hne mid hrun.2
  rw [native_grid_length] at hj
  have hgi:=grow_inv .decision C F hp (i+1)
  rw [←native_grid_grow F C (i+1) H _ hgi hH hF] at hout
  exact ⟨_,by unfold rowCost;omega,d,hd,output,chain hm hg,hout⟩

def costSum (n:Nat):Nat→Nat
| 0=>0
| i+1=>costSum n i+rowCost (n+1+i)

theorem costSum_bound (n i:Nat) : costSum n i ≤ i*rowCost (n+1+i) := by
  induction i with
  | zero=>simp [costSum]
  | succ i ih=>
    rw [costSum,Nat.succ_mul]
    have hh:rowCost (n+1+i)≤rowCost (n+1+(i+1)):=by unfold rowCost;omega
    exact Nat.add_le_add (Nat.le_trans ih (Nat.mul_le_mul_left _ hh)) hh

theorem online_prepared (F:PaperI.Native.Bits) (C:Code)
    (hp:parseMarked .decision (ATG.PaperII.Loader.markedCode .decision C)=some C)
    (t:Nat) (Z:List PaperI.Native.Config) (hz:firstTerminalRows .decision C F t Z)
    (input:Tape) (hte:TapeEquiv input (preparedTape F (PaperI.Native.initial .decision (some C) 0) (F.length+1) [] [])) :
    ∃ k,k≤costSum F.length t+1 ∧
    (steps (physicalCaller C) ⟨.running (physicalCaller C).start,input⟩ k).state=
      .halted (if (Z.getD t (PaperI.Native.initial .decision (some C) t)).state=C.q then .accept else .reject) := by
  have hrec:=grow_record .decision C F hp t Z hz
  have hrun (i:Nat) (hi:i ≤ t): ∃ k,k≤costSum F.length i ∧
      ∃ s:Fin (C.q+2),s.val=(growRun .decision C F i).state ∧ ∃ output,
      steps (physicalCaller C) ⟨.running (physicalCaller C).start,input⟩ k=
        ⟨.running (oldFor extendGrid (C.q+2) (readyState C s)),output⟩ ∧
      TapeEquiv output (preparedTape F (growRun .decision C F i) (F.length+1+i) [] []) := by
    induction i with
    | zero =>
      refine ⟨0,le_rfl,⟨0,by omega⟩,?_,input,?_,?_⟩
      · exact (source_initial_state _ _ hp 0).symm
      · rfl
      · exact hte
    | succ i ih =>
      obtain ⟨k,hk,s,hs,output,hr,he⟩:=ih (by omega)
      obtain ⟨j,hj,d,hd,out,hjrun,hjt⟩:=online_one F C hp i (F.length+1+i)
          (by omega) (by omega) (hrec.1 i (by omega)) s hs output he
      refine ⟨k+j,?_,d,hd,out,chain hr hjrun,?_⟩
      · rw [costSum]; omega
      · simpa [Nat.add_assoc] using hjt
  obtain ⟨k,hk,s,hs,out,hr,_⟩:=hrun t le_rfl
  have ht:C.q≤s.val:=by
    rw [hs,hrec.2]; rcases hz.2.2.2 with h|h <;> omega
  refine ⟨k+1,by omega,?_⟩
  rw [steps_add,hr]
  simp only [steps]
  simp only [physicalCaller,oldFor]
  rw [dyn_terminal C extendGrid s ht,hs,hrec.2]

/-- From fresh ordinary raw input, one actual compiled program per code,
no future degree or elapsed in its transition table. -/
theorem actual_dynamic_simulation :
    ∃ n,∃ M:TM n,∃ p:PNP.Complexity.Polynomial,∀ (F:PaperI.Native.Bits) (C:Code),
      ∀ (hp:parseMarked .decision (ATG.PaperII.Loader.markedCode .decision C)=some C)
      (t:Nat) (Z:List PaperI.Native.Config) (hz:firstTerminalRows .decision C F t Z),
      ∃ k,k≤p.eval F.length+initializerTime F.length 1+costSum F.length t+1 ∧
      (steps (PNP.TM.seq (PNP.TM.seq M initializer) (physicalCaller C))
        (initConfig (PNP.TM.seq (PNP.TM.seq M initializer) (physicalCaller C)) F) k).state=
       .halted (if (Z.getD t (PaperI.Native.initial .decision (some C) t)).state=C.q then .accept else .reject) := by
  obtain ⟨n,M,p,hM⟩ := constant_initialization
  refine ⟨n,M,p,?_⟩
  intro F C hp t Z hz
  obtain ⟨a,ha,mid,hr,hEq⟩:=hM F C
  obtain ⟨b,hb,hstate⟩:=online_prepared F C hp t Z hz mid hEq
  let s := if (Z.getD t (PaperI.Native.initial .decision (some C) t)).state=C.q then HaltState.accept else HaltState.reject
  let output := (steps (physicalCaller C) ⟨.running (physicalCaller C).start,mid⟩ b).tape
  have hout : steps (physicalCaller C) ⟨.running (physicalCaller C).start,mid⟩ b=⟨.halted s,output⟩:=by
    cases he:steps (physicalCaller C) ⟨.running (physicalCaller C).start,mid⟩ b
    simp_all [output,s]
  obtain ⟨k,hk,hfin⟩:=seq_bounded_runs (PNP.TM.seq M initializer) (physicalCaller C) _ _ _ a b s hr hout
  exact ⟨k,by omega,congrArg PNP.TM.Config.state hfin⟩

#print axioms actual_dynamic_simulation
#print axioms costSum_bound
#print axioms online_prepared
#print axioms online_one
end
end A2958
