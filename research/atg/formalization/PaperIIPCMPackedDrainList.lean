import PaperIIPCMNativePhaseList

/-! Actual multi-sector output location and drain using fixed native
phase-list offsets. All skipped data remain unchanged and no append
occurs. The fifth output sector is reached after four skips; the
drain reads its actual data trits and emits precisely one marker.
This suffix can be attached to any previously compiled true phase. -/
namespace ATG.PaperII.PCMPackedDrainList
open PaperI.Native PCMSearchTwin PCMVirtualSector
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset width spec transfer)
open PCMSearchPhase (cfg2 run)
open PCMFiveSector renaming offset -> sectorOffset
open PCMFiveSector (adjacent)
open PCMCutoff (iter iter_add)

def skipPhase (M : Bool) : Phase := (PCMOutputSkip.spec,M)

def advanceSpec : PCMSearchTwin.Spec where
  q:=3
  action:=fun s _ w v=>⟨s+1,1,w,2,v,1,0⟩
  pos:=by decide
  legal:=by intro s a w v hs ha hw hv;simp [hw,hv];omega

def advancePhase (M : Bool) : Phase := (advanceSpec,M)
def drainPhase (M : Bool) : Phase := (PCMOutputDrain.spec,M)
def suffix (M : Bool) : List Phase := List.replicate 4 (skipPhase M)++[advancePhase M,drainPhase M]

theorem advanceRun (F : Word) (T h k l n : Nat) (A B : List Nat) (out : Word)
    (hn:n≤3) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) :
    run advanceSpec F (cfg T 0 h k l A B out) n=cfg T n h (k+n) l A B out := by
  induction n with
  | zero=>simp [run,iter]
  | succ n ih=>
    change step .search (some (code advanceSpec)) F (run advanceSpec F (cfg T 0 h k l A B out) n)=_
    rw [ih (by omega),step_live _ _ _ _ _ _ _ _ _ _ (by change n<3;omega)
      (PCMClockSplice.read_good _ _ gA) (PCMClockSplice.read_good _ _ gB)]
    simp [advanceSpec,moveInput,moveHead,hh,appendAction,Nat.add_assoc]

theorem skipMany (pre post : List Phase) (M : Bool) (F : Word) (T L h l i n : Nat)
    (A B : List Nat) (out : Word) (hh:h≤F.length+1) (gA:Good A) (gB:Good B)
    (sectors:∀ j<n,∃ h' D,Sector A (sectorOffset 0 L (i+j)) L h' D) :
    ∃ t≤n*(2*L+5),iter (step .search (some (code (spec (pre++List.replicate n (skipPhase M)++post)))) F)
      (cfg2 M T (offset pre) h (sectorOffset 0 L i) l A B out) t=
      cfg2 M T (offset (pre++List.replicate n (skipPhase M))) h (sectorOffset 0 L (i+n)) l A B out := by
  induction n generalizing pre i with
  | zero=>exact ⟨0,by simp,by simp [iter]⟩
  | succ n ih =>
    let p:=skipPhase M
    obtain ⟨h',D,S⟩:=sectors 0 (by omega)
    have S':Sector A (sectorOffset 0 L i) L h' D:=by simpa using S
    have hfirst:run p.1 F (cfg T 0 h (sectorOffset 0 L i) l A B out) (2*L+5)=
      cfg T p.1.q h (sectorOffset 0 L (i+1)) l A B out := by
      have he:=PCMOutputSkip.skipAll F T (sectorOffset 0 L i) L h l h' A B out D hh gB S'
      rw [adjacent] at he
      exact he
    obtain ⟨u,hu,hr⟩:=transfer pre p (List.replicate n p++post) F T h (sectorOffset 0 L i) l (2*L+5)
      h (sectorOffset 0 L (i+1)) l A B A B out out gA gB hfirst
    have hS:∀ j<n,∃ h' D,Sector A (sectorOffset 0 L (i+1+j)) L h' D:=by
      intro j hj
      simpa [Nat.add_assoc,Nat.add_comm 1] using sectors (j+1) (by omega)
    obtain ⟨v,hv,hs⟩:=ih (pre++[p]) (i+1) hS
    have heq:pre++List.replicate (n+1) p++post=(pre++[p])++List.replicate n p++post:=by
      simp [List.replicate_succ,List.append_assoc]
    have heq':pre++List.replicate (n+1) p=pre++p::(List.replicate n p):=by simp [List.replicate_succ]
    change ∃ t≤(n+1)*(2*L+5),iter (step .search (some (code (spec (pre++List.replicate (n+1) p++post)))) F)
      (cfg2 M T (offset pre) h (sectorOffset 0 L i) l A B out) t=
      cfg2 M T (offset (pre++List.replicate (n+1) p)) h (sectorOffset 0 L (i+(n+1))) l A B out
    refine ⟨u+v,?_,?_⟩
    · rw [Nat.succ_mul];omega
    · have hr':iter (step .search (some (code (spec (pre++List.replicate (n+1) p++post)))) F)
          (cfg2 M T (offset pre) h (sectorOffset 0 L i) l A B out) u=
        cfg2 M T (offset (pre++[p])) h (sectorOffset 0 L (i+1)) l A B out:=by
        simpa [p,skipPhase,List.replicate_succ,List.append_assoc] using hr
      rw [iter_add,hr',heq]
      simpa [List.replicate_succ,List.append_assoc,Nat.add_assoc,Nat.add_comm 1] using hs

theorem drainSuffix (pre : List Phase) (M : Bool) (F : Word) (T L h l : Nat)
    (A B : List Nat) (out : Word) (hh:h≤F.length+1) (gA:Good A) (gB:Good B) (ho:out.length≤L)
    (sectors:∀ i<4,∃ h' D,Sector A (sectorOffset 0 L i) L h' D)
    (S:Sector A (sectorOffset 0 L 4) L out.length (fun j=>(PCMSearchBuffer.buffer L out).getD j 0)) :
    ∃ n≤8*L+2*out.length+25,iter (step .search (some (code (spec (pre++suffix M)))) F)
      (cfg2 M T (offset pre) h 0 l A B []) n=
      cfg2 M T (width (pre++suffix M)) h (cell (sectorOffset 0 L 4) out.length) l A B (mark out) := by
  let p:=skipPhase M
  let ap:=advancePhase M
  let dp:=drainPhase M
  let pre1:=pre++List.replicate 4 p
  let pre2:=pre1++[ap]
  let full:=pre2++[dp]
  have sectors0:∀ j<4,∃ h' D,Sector A (sectorOffset 0 L (0+j)) L h' D:=by simpa using sectors
  obtain ⟨u,hu,hr⟩:=skipMany pre [ap,dp] M F T L h l 0 4 A B [] hh gA gB sectors0
  have hr':iter (step .search (some (code (spec full))) F) (cfg2 M T (offset pre) h 0 l A B []) u=
    cfg2 M T (offset pre1) h (sectorOffset 0 L 4) l A B []:=by
    simpa [full,pre2,pre1,p,ap,dp,sectorOffset,List.append_assoc] using hr
  have adv:run ap.1 F (cfg T 0 h (sectorOffset 0 L 4) l A B []) 3=
      cfg T ap.1.q h (cell (sectorOffset 0 L 4) 0) l A B []:=by
    simpa [ap,advancePhase,advanceSpec,cell] using advanceRun F T h (sectorOffset 0 L 4) l 3 A B [] (by decide) hh gA gB
  obtain ⟨v,hv,hs⟩:=transfer pre1 ap [dp] F T h (sectorOffset 0 L 4) l 3 h
    (cell (sectorOffset 0 L 4) 0) l A B A B [] [] gA gB adv
  have hs':iter (step .search (some (code (spec full))) F)
      (cfg2 M T (offset pre1) h (sectorOffset 0 L 4) l A B []) v=
      cfg2 M T (offset pre2) h (cell (sectorOffset 0 L 4) 0) l A B []:=by
    simpa [ap,dp,full,pre2,advancePhase,List.append_assoc] using hs
  obtain ⟨w,hw,hdr⟩:=transfer pre2 dp [] F T h (cell (sectorOffset 0 L 4) 0) l (2*out.length+1)
    h (cell (sectorOffset 0 L 4) out.length) l A B A B [] (mark out) gA gB
    (PCMOutputDrain.emitAll F T (sectorOffset 0 L 4) L h l A B out hh gB ho S)
  have hdr':iter (step .search (some (code (spec full))) F)
      (cfg2 M T (offset pre2) h (cell (sectorOffset 0 L 4) 0) l A B []) w=
      cfg2 M T (offset full) h (cell (sectorOffset 0 L 4) out.length) l A B (mark out):=by
    simpa [dp,drainPhase,full] using hdr
  have hf:full=pre++suffix M:=by simp [full,pre2,pre1,suffix,p,ap,dp,List.append_assoc]
  have hstep:step .search (some (code (spec full))) F
    (cfg2 M T (offset full) h (cell (sectorOffset 0 L 4) out.length) l A B (mark out))=
    cfg2 M T (width full) h (cell (sectorOffset 0 L 4) out.length) l A B (mark out):=by
    have hq:offset full<(spec full).q:=by
      have he:=PCMNativePhaseList.width_append full []
      simp only [List.append_nil,PCMNativePhaseList.width] at he
      change offset full<width full
      omega
    have hact:∀ a w v,(spec full).action (offset full) a w v=⟨width full,1,w,1,v,1,0⟩:=by
      intro a w v
      change PCMNativePhaseList.action full (offset full) a w v=_
      have he:=PCMNativePhaseList.action_append full [] 0 a w v
      simp [PCMNativePhaseList.action,PCMNativePhaseList.shift] at he
      have hwidth:=PCMNativePhaseList.width_append full []
      simp [PCMNativePhaseList.width] at hwidth
      rw [he,hwidth]
    cases M with
    | false =>
      simp only [cfg2,Bool.false_eq_true,if_false]
      rw [step_live _ _ _ _ _ _ _ _ _ _ hq (PCMClockSplice.read_good _ _ gA) (PCMClockSplice.read_good _ _ gB),hact]
      simp [moveInput,moveHead,hh,appendAction]
    | true =>
      simp only [cfg2,if_true]
      rw [step_live _ _ _ _ _ _ _ _ _ _ hq (PCMClockSplice.read_good _ _ gB) (PCMClockSplice.read_good _ _ gA),hact]
      simp [moveInput,moveHead,hh,appendAction]
  rw [←hf]
  refine ⟨u+v+w+1,by omega,?_⟩
  rw [iter,iter_add _ _ (u+v) w,iter_add _ _ u v,hr',hs',hdr',hstep]

#print axioms skipMany
#print axioms drainSuffix
end ATG.PaperII.PCMPackedDrainList
