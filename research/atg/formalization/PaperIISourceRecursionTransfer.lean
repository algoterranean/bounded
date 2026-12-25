import PaperIISourceRecursionCyclicSpec
import PaperIIPCMTablesCyclicTransfer
set_option maxHeartbeats 800000
namespace ATG.PaperII.SourceRecursionTransfer
open PaperI.Native PCMSearchTwin SourceRecursionCyclic
open PCMNativePhaseList (Phase offset width)
open PCMSearchPhase (run cfg2)
open PCMClockSplice (Good read_good)
open PCMCutoff (iter iter_add)

def cuts (P:Spec)(pre p0 p1:List Phase):List Nat:=
  [forkAt P pre false,forkAt P pre true,jumpAt P pre false,jumpAt P pre true,
    exitAt P pre p0 p1 false,exitAt P pre p0 p1 true]

theorem cut_decomp (P:Spec)(pre p0 p1:List Phase)(z:Nat)(hz:z∈cuts P pre p0 p1):
    ∃ a b:List Phase,full P pre p0 p1=a++fork::b ∧ offset a=z:=by
  simp only [cuts,List.mem_cons,List.mem_nil_iff,or_false] at hz
  rcases hz with rfl|rfl|rfl|rfl|rfl|rfl
  · refine ⟨pre,[body P false,reset false,fork]++segment P true++p0++[fork]++p1++[fork],?_,rfl⟩
    simp [full,loopPrefix,segment,List.append_assoc]
  · refine ⟨pre++segment P false,[body P true,reset true,fork]++p0++[fork]++p1++[fork],?_,rfl⟩
    simp [full,loopPrefix,segment,List.append_assoc]
  · refine ⟨pre++[fork,body P false,reset false],segment P true++p0++[fork]++p1++[fork],?_,?_⟩
    · simp [full,loopPrefix,segment,List.append_assoc]
    · simp [jumpAt,resetAt,bodyAt,forkAt,before,PCMNativePhaseList.offset_append,offset,PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop];omega
  · refine ⟨(pre++segment P false)++[fork,body P true,reset true],p0++[fork]++p1++[fork],?_,?_⟩
    · simp [full,loopPrefix,segment,List.append_assoc]
    · simp [jumpAt,resetAt,bodyAt,forkAt,before,PCMNativePhaseList.offset_append,offset,PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop];omega
  · refine ⟨loopPrefix P pre++p0,p1++[fork],?_,?_⟩
    · simp [full,List.append_assoc]
    · simp [tailAt,exitAt,PCMNativePhaseList.offset_append]
  · refine ⟨loopPrefix P pre++p0++[fork]++p1,[],?_,?_⟩
    · simp [full,List.append_assoc]
    · simp [tailAt,exitAt,PCMNativePhaseList.offset_append,offset,PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop];omega

theorem same_step (P:Spec)(pre p0 p1:List Phase)(G:Word)(T s h k l:Nat)(A B:List Nat)(out:Word)
    (gA:Good A)(gB:Good B)(safe:s∉cuts P pre p0 p1):
    step .search (some (code (machine P pre p0 p1))) G (cfg T s h k l A B out)=
    step .search (some (code (PCMNativePhaseList.spec (full P pre p0 p1)))) G (cfg T s h k l A B out):=by
  have he:∀ j∈cuts P pre p0 p1,s≠j:=by intro j hj h; exact safe (h ▸ hj)
  have h1:=he (forkAt P pre false) (by simp [cuts])
  have h2:=he (forkAt P pre true) (by simp [cuts])
  have h3:=he (jumpAt P pre false) (by simp [cuts])
  have h4:=he (jumpAt P pre true) (by simp [cuts])
  have h5:=he (exitAt P pre p0 p1 false) (by simp [cuts])
  have h6:=he (exitAt P pre p0 p1 true) (by simp [cuts])
  by_cases hs:s<(machine P pre p0 p1).q
  · rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB),
      step_live (PCMNativePhaseList.spec (full P pre p0 p1)) _ _ _ _ _ _ _ _ _ (show s<(PCMNativePhaseList.spec (full P pre p0 p1)).q from hs) (read_good _ _ gA) (read_good _ _ gB)]
    simp [machine,action,PCMNativePhaseList.spec,h1,h2,h3,h4,h5,h6]
  · rw [terminal_frozen (show (code (machine P pre p0 p1)).q≤(cfg T s h k l A B out).state by exact Nat.le_of_not_gt hs),
      terminal_frozen (show (code (PCMNativePhaseList.spec (full P pre p0 p1))).q≤(cfg T s h k l A B out).state by exact Nat.le_of_not_gt hs)]

theorem same_run (P:Spec)(pre p0 p1:List Phase)(G:Word)(T s h k l n:Nat)(A B:List Nat)(out:Word)
    (gA:Good A)(gB:Good B)
    (safe:∀ j<n,(run (PCMNativePhaseList.spec (full P pre p0 p1)) G (cfg T s h k l A B out) j).state∉cuts P pre p0 p1):
    run (machine P pre p0 p1) G (cfg T s h k l A B out) n=
    run (PCMNativePhaseList.spec (full P pre p0 p1)) G (cfg T s h k l A B out) n:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change step .search (some (code (machine P pre p0 p1))) G
      (run (machine P pre p0 p1) G (cfg T s h k l A B out) n)=
      step .search (some (code (PCMNativePhaseList.spec (full P pre p0 p1)))) G
      (run (PCMNativePhaseList.spec (full P pre p0 p1)) G (cfg T s h k l A B out) n)
    rw [ih (fun j hj=>safe j (by omega))]
    obtain ⟨v,x,j,m,C,D,o,he,hC,hD⟩:=PCMSearchPhase.shape _ G T s h k l A B out n gA gB
    have hs:=safe n (by omega)
    rw [he] at hs ⊢
    exact same_step _ _ _ _ _ _ _ _ _ _ _ _ _ hC hD hs

theorem transfer_endpoint (P:Spec)(pre p0 p1:List Phase)(G:Word)(T s h k l n v x j m:Nat)
    (A B C D:List Nat)(out out':Word)(gA:Good A)(gB:Good B)
    (window:∀ z∈cuts P pre p0 p1,z<s∨v≤z)
    (hr:run (PCMNativePhaseList.spec (full P pre p0 p1)) G (cfg T s h k l A B out) n=cfg T v x j m C D out'):
    run (machine P pre p0 p1) G (cfg T s h k l A B out) n=cfg T v x j m C D out':=by
  rw [same_run P pre p0 p1 G T s h k l n A B out gA gB]
  · exact hr
  · intro q hq hz
    let z:=(run (PCMNativePhaseList.spec (full P pre p0 p1)) G (cfg T s h k l A B out) q).state
    have hZ:z∈cuts P pre p0 p1:=hz
    obtain ⟨a,b,he,ho⟩:=cut_decomp P pre p0 p1 z hZ
    have hw:=window z hZ
    rw [←ho] at hw
    have hz':(run (PCMNativePhaseList.spec (a++fork::b)) G (cfg T s h k l A B out) q).state=offset a:=by
      rw [←he,ho]
    rcases hw with hLo|hHi
    · exact (PCMTablesCyclicTransfer.avoid_after a b G T s h k l n A B out gA gB (by omega) q hq) hz'
    · have hend:(run (PCMNativePhaseList.spec (a++fork::b)) G (cfg T s h k l A B out) n).state≤offset a:=by
        rw [←he,hr];exact hHi
      exact (PCMTablesCyclicTransfer.avoid_fork a b G T s h k l n A B out gA gB hend q hq) hz'

#print axioms cut_decomp
#print axioms same_step
#print axioms same_run
#print axioms transfer_endpoint
end ATG.PaperII.SourceRecursionTransfer
