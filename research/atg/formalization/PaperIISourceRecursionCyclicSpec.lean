import PaperIISourceRecursionHandoff
import PaperIIPCMNativePhaseList
import PaperIIPCMTablesCyclicLink
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.SourceRecursionCyclic
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good)
open PCMNativePhaseList (Phase offset LegalAction)
open PCMSearchPhase (RuleAt run cfg2)
open PCMCompositionPhases (silentCounter)
open SourceRecursionShift (spec)
open PCMCutoff (iter iter_add)

abbrev fork : Phase := PCMTablesCyclicLink.fork
def body (P:SourceRecursionShift.Search) (M:Bool):Phase :=
  (silentCounter (PCMSourceSimulator.spec (SourceRecursionShift.spec P M)),false)
def reset (M:Bool):Phase := (silentCounter (SourceRecursionReset.resetSpec M),false)
def segment (P:SourceRecursionShift.Search) (M:Bool):List Phase := [fork,body P M,reset M,fork]
def before (P:SourceRecursionShift.Search) (pre:List Phase) (M:Bool):List Phase :=
  if M then pre++segment P false else pre
def loopPrefix (P:SourceRecursionShift.Search) (pre:List Phase):List Phase := pre++segment P false++segment P true

def full (P:SourceRecursionShift.Search) (pre p0 p1:List Phase):List Phase :=
  loopPrefix P pre++p0++[fork]++p1++[fork]
def forkAt (P:SourceRecursionShift.Search) (pre:List Phase) (M:Bool):Nat := offset (before P pre M)
def bodyAt (P:SourceRecursionShift.Search) (pre:List Phase) (M:Bool):Nat := forkAt P pre M+1
def resetAt (P:SourceRecursionShift.Search) (pre:List Phase) (M:Bool):Nat := bodyAt P pre M+(body P M).1.q
def jumpAt (P:SourceRecursionShift.Search) (pre:List Phase) (M:Bool):Nat := resetAt P pre M+(reset M).1.q
def tailAt (P:SourceRecursionShift.Search) (pre p0:List Phase) (M:Bool):Nat :=
  offset (loopPrefix P pre)+(if M then offset p0+1 else 0)
def exitAt (P:SourceRecursionShift.Search) (pre p0 p1:List Phase) (M:Bool):Nat :=
  tailAt P pre p0 M+offset (if M then p1 else p0)
def action (P:SourceRecursionShift.Search) (pre p0 p1:List Phase) (s a w v:Nat):Action :=
  if s=forkAt P pre false then
    ⟨if a=2 then bodyAt P pre false else tailAt P pre p0 false,1,w,1,v,1,0⟩
  else if s=forkAt P pre true then
    ⟨if a=2 then bodyAt P pre true else tailAt P pre p0 true,1,w,1,v,1,0⟩
  else if s=jumpAt P pre false then ⟨forkAt P pre true,2,w,1,v,1,0⟩
  else if s=jumpAt P pre true then ⟨forkAt P pre false,2,w,1,v,1,0⟩
  else if s=exitAt P pre p0 p1 false ∨ s=exitAt P pre p0 p1 true then
    ⟨PCMNativePhaseList.width (full P pre p0 p1),1,w,1,v,1,0⟩
  else PCMNativePhaseList.action (full P pre p0 p1) s a w v

theorem fork0 (P:SourceRecursionShift.Search) (pre:List Phase):forkAt P pre false=offset pre:=rfl
theorem fork1 (P:SourceRecursionShift.Search) (pre:List Phase):forkAt P pre true=jumpAt P pre false+1:=by
  simp [forkAt,before,jumpAt,resetAt,bodyAt,segment,PCMNativePhaseList.offset_append,offset,
    PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop]
  omega
theorem tail0 (P:SourceRecursionShift.Search) (pre p0:List Phase):tailAt P pre p0 false=jumpAt P pre true+1:=by
  simp [tailAt,loopPrefix,jumpAt,resetAt,bodyAt,forkAt,before,segment,PCMNativePhaseList.offset_append,offset,
    PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop]
  omega
theorem tail1 (P:SourceRecursionShift.Search) (pre p0 p1:List Phase):tailAt P pre p0 true=exitAt P pre p0 p1 false+1:=by
  simp [tailAt,exitAt];omega
theorem width_offset (ps:List Phase):PCMNativePhaseList.width ps=offset ps+1 := by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp only [PCMNativePhaseList.width,offset,ih];omega

theorem width_eq (P:SourceRecursionShift.Search) (pre p0 p1:List Phase):PCMNativePhaseList.width (full P pre p0 p1)=exitAt P pre p0 p1 true+2:=by
  rw [width_offset]
  simp [full,exitAt,tailAt,PCMNativePhaseList.offset_append,offset,
    PCMTablesCyclicLink.fork,PCMTablesCyclicLink.noop]
  omega

theorem ordered (P:SourceRecursionShift.Search) (pre p0 p1:List Phase):
    forkAt P pre false < bodyAt P pre false ∧ bodyAt P pre false < resetAt P pre false ∧
    resetAt P pre false < jumpAt P pre false ∧ jumpAt P pre false < forkAt P pre true ∧
    forkAt P pre true < bodyAt P pre true ∧ bodyAt P pre true < resetAt P pre true ∧
    resetAt P pre true < jumpAt P pre true ∧ jumpAt P pre true < tailAt P pre p0 false ∧
    tailAt P pre p0 false ≤ exitAt P pre p0 p1 false ∧ exitAt P pre p0 p1 false < tailAt P pre p0 true ∧
    tailAt P pre p0 true ≤ exitAt P pre p0 p1 true ∧ exitAt P pre p0 p1 true < PCMNativePhaseList.width (full P pre p0 p1) := by
  have h1:=(body P false).1.pos;have h2:=(body P true).1.pos
  have h3:=(reset false).1.pos;have h4:=(reset true).1.pos
  have h5:=fork1 P pre;have h6:=tail0 P pre p0;have h7:=tail1 P pre p0 p1;have h8:=width_eq P pre p0 p1
  dsimp [bodyAt,resetAt,jumpAt,exitAt] at h5 h6 h7 h8 ⊢
  omega

theorem action_legal (P:SourceRecursionShift.Search) (pre p0 p1:List Phase) (s a w v:Nat)
    (hs:s<PCMNativePhaseList.width (full P pre p0 p1)) (ha:a<4) (hw:w<3) (hv:v<3):
    LegalAction (PCMNativePhaseList.width (full P pre p0 p1)) (action P pre p0 p1 s a w v) := by
  have ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12⟩:=ordered P pre p0 p1
  unfold action
  split
  · split <;> simp [LegalAction,hw,hv] <;> omega
  · split
    · split <;> simp [LegalAction,hw,hv] <;> omega
    · split
      · simp [LegalAction,hw,hv];omega
      · split
        · simp [LegalAction,hw,hv];omega
        · split
          · simp [LegalAction,hw,hv]
          · exact PCMNativePhaseList.action_legal _ _ _ _ _ hs ha hw hv

def machine (P:SourceRecursionShift.Search) (pre p0 p1:List Phase):Spec where
  q:=PCMNativePhaseList.width (full P pre p0 p1)
  action:=action P pre p0 p1
  pos:=PCMNativePhaseList.width_pos _
  legal:=action_legal P pre p0 p1

def ordinary (P:SourceRecursionShift.Search) (pre p0 p1:List Phase) (start len:Nat):Prop :=
  ∀ j<len, (start+j≠forkAt P pre false) ∧ (start+j≠forkAt P pre true) ∧
    (start+j≠jumpAt P pre false) ∧ (start+j≠jumpAt P pre true) ∧
    (start+j≠exitAt P pre p0 p1 false) ∧ (start+j≠exitAt P pre p0 p1 true)

theorem phase_at (P:SourceRecursionShift.Search) (pre p0 p1 before after:List Phase) (p:Phase)
    (he:full P pre p0 p1=before++p::after)
    (ho:ordinary P pre p0 p1 (offset before) p.1.q):
    RuleAt (machine P pre p0 p1) p.1 p.2 (offset before) := by
  have h:=PCMNativePhaseList.phase_at before p after
  refine ⟨?_,?_⟩
  · change offset before+p.1.q≤PCMNativePhaseList.width (full P pre p0 p1)
    rw [he];exact h.1
  · intro s a w v hs ha hw hv
    obtain ⟨h1,h2,h3,h4,h5,h6⟩:=ho s hs
    have hr:=h.2 s a w v hs ha hw hv
    change (if p.2 then PCMNativePhaseList.action (before++p::after) (offset before+s) a v w
      else PCMNativePhaseList.action (before++p::after) (offset before+s) a w v)=_ at hr
    change (if p.2 then action P pre p0 p1 (offset before+s) a v w
      else action P pre p0 p1 (offset before+s) a w v)=_
    simpa [action,h1,h2,h3,h4,h5,h6,he] using hr

end ATG.PaperII.SourceRecursionCyclic
#print axioms ATG.PaperII.SourceRecursionCyclic.fork0
#print axioms ATG.PaperII.SourceRecursionCyclic.fork1
#print axioms ATG.PaperII.SourceRecursionCyclic.tail0
#print axioms ATG.PaperII.SourceRecursionCyclic.tail1
#print axioms ATG.PaperII.SourceRecursionCyclic.width_offset
#print axioms ATG.PaperII.SourceRecursionCyclic.width_eq
#print axioms ATG.PaperII.SourceRecursionCyclic.ordered
#print axioms ATG.PaperII.SourceRecursionCyclic.action_legal
#print axioms ATG.PaperII.SourceRecursionCyclic.phase_at
