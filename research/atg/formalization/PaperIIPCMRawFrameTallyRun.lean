import PaperIIPCMRawFrameTally
import PaperIIPCMDynamicRFull
import PaperIISourceVirtualWhole
set_option maxHeartbeats 600000
namespace ATG.PaperII.PCMRawFrameTallyRun
open PaperI.Native
open PCMDecisionFull (Action Spec cfg code code_legal)
open SourceVirtualInput (Search inputTape originTape symbol vMove)
open PCMRawFrameTally (tally tally_good tally_append)
open PCMClockSplice (Good read_good zeroTape)
open PCMKernelClosure
open PCMCutoff (iter)

def firstFlag (out:Word):Nat:=match out with
  | []=>0
  | false::_=>1
  | true::_=>2
theorem flag_bound (w:Word):firstFlag w<3:=by cases w with
  | nil=>decide
  | cons a as=>cases a<;>simp [firstFlag]

def update (f o:Nat):Nat:=if f=0 then o else f
theorem flag_update (w:Word)(o:Nat)(ho:o<3):
    firstFlag (w++appendAction .search o)=update (firstFlag w) o:=by
  cases w with
  | nil=>
    have oo:o=0∨o=1∨o=2:=by omega
    rcases oo with rfl|rfl|rfl <;> rfl
  | cons a as=>cases a<;>rfl

def mapped (P:Search)(s f:Nat):Nat:=
  if s<P.q then 3*s+f else if s=P.q ∧ f=2 then 3*P.q else 3*P.q+1

def action (P:Search)(s _ a b c d _ :Nat):Action:=
  let r:=P.action (s/3) (symbol c d) a b
  let f:=update (s%3) r.out
  let mv:=vMove (symbol c d) r.inputMove
  ⟨mapped P r.dest f,1,r.write,r.workMove,r.write2,r.workMove2,c,mv,d,mv,2,2⟩

/-- Fixed actual native state table stores the first emitted source bit
in a three-state product, and writes a unary tick each source step. -/
def spec (P:Search):Spec where
  q:=3*P.q
  action:=action P
  pos:=by have:=P.pos;omega
  legal:=by
    intro s u a b c d e hs hu ha hb hc hd he
    have hs':s/3<P.q:=by omega
    have hsym:=SourceVirtualInput.symbol_bound c d hc
    obtain ⟨hr,hm,h1,h2,h3,h4,ho⟩:=P.legal (s/3) _ _ _ hs' hsym ha hb
    let r:=P.action (s/3) (symbol c d) a b
    have hf:update (s%3) r.out<3:=by unfold update;split <;> omega
    have hd':mapped P r.dest (update (s%3) r.out)≤3*P.q+1:=by
      unfold mapped
      split
      · rename_i h
        have hF: update (s%3) r.out≤2:=Nat.le_of_lt_succ hf
        have hD:r.dest+1≤P.q:=Nat.succ_le_iff.mpr h
        omega
      · split <;> omega
    have hmv:vMove (symbol c d) r.inputMove<3:=by unfold vMove;split<;>omega
    exact ⟨hd',by change 1<3;decide,h1,h2,h3,h4,hc,hmv,hd,hmv,by change 2<3;decide,by change 2<3;decide⟩

def lift (P:Search)(T:Nat)(F:Word)(ext n:Nat)(z:Config):Config:=
  cfg (mapped P z.state (firstFlag z.output)) ext (z.workHeads.getD 0 0)
    (z.workHeads.getD 1 0) z.inputHead z.inputHead (n+1)
    (z.workCells.getD 0 []) (z.workCells.getD 1 []) (inputTape T F) (originTape T) (tally T n)

theorem lift_cfg (P:Search)(T:Nat)(F:Word)(ext n s h k l:Nat)(A B:List Nat)(out:Word):
    lift P T F ext n (PCMSearchTwin.cfg T s h k l A B out)=
    cfg (mapped P s (firstFlag out)) ext k l h h (n+1) A B (inputTape T F) (originTape T) (tally T n):=rfl

theorem tick (P:Search)(F G:Word)(T ext n s h k l:Nat)(A B:List Nat)(out:Word)
    (hs:s<P.q)(he:ext≤G.length+1)(hh:h≤F.length+1)(hT:F.length+1≤T)(hn:n+1≤T)
    (ha:Good A)(hb:Good B):
    step .decision (some (code (spec P))) G (lift P T F ext n (PCMSearchTwin.cfg T s h k l A B out))=
      lift P T F ext (n+1) (step .search (some (PCMSearchTwin.code P)) F (PCMSearchTwin.cfg T s h k l A B out)):=by
  let r:=P.action s (inputSymbol F h) (A.getD k 0) (B.getD l 0)
  obtain ⟨hr,hm,h1,h2,h3,h4,ho⟩:=P.legal s _ _ _ hs (inputSymbol_bound _ _) (read_good _ _ ha) (read_good _ _ hb)
  have hf:=flag_bound out
  have hstate:mapped P s (firstFlag out)<(spec P).q:=by change mapped P s (firstFlag out)<3*P.q;unfold mapped;rw [if_pos hs];omega
  rw [lift_cfg,PCMDecisionFull.step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ hstate (read_good _ _ ha) (read_good _ _ hb)
    (read_good _ _ (SourceVirtualInput.input_good _ _)) (read_good _ _ (SourceVirtualInput.origin_good _))
    (read_good _ _ (tally_good _ _)),
    PCMSearchTwin.step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ ha) (read_good _ _ hb),lift_cfg]
  have hdiv:(3*s+firstFlag out)/3=s:=by omega
  have hmod:(3*s+firstFlag out)%3=firstFlag out:=by omega
  have hmove:=SourceVirtualInput.move_exact F h r.inputMove hh hm
  have hflag:=flag_update out r.out ho
  simp only [mapped,hs,if_true,spec,action,hdiv,hmod,SourceVirtualInput.symbol_exact]
  change cfg (mapped P r.dest (update (firstFlag out) r.out)) (moveInput G.length ext 1)
      (moveHead k r.workMove) (moveHead l r.workMove2) (moveHead h (vMove (inputSymbol F h) r.inputMove))
      (moveHead h (vMove (inputSymbol F h) r.inputMove)) (moveHead (n+1) 2) (A.set k r.write)
      (B.set l r.write2) ((inputTape T F).set h ((inputTape T F).getD h 0))
      ((originTape T).set h ((originTape T).getD h 0)) ((tally T n).set (n+1) 2)=
      cfg (mapped P r.dest (firstFlag (out++appendAction .search r.out))) ext
      (moveHead k r.workMove) (moveHead l r.workMove2) (moveInput F.length h r.inputMove)
      (moveInput F.length h r.inputMove) (n+1+1) (A.set k r.write) (B.set l r.write2) (inputTape T F) (originTape T) (tally T (n+1))
  rw [PCMRight.set_same,PCMRight.set_same,tally_append _ _ hn,hmove,hflag]
  simp [moveInput,moveHead,Nat.min_eq_right he]

/-- One fixed normalized actual source, on the precisely materialized
marked query. No choice of verifier code by lane or certificate. -/
theorem fixed_source:
    PCMNormalizeSearch.TotalRaw (fun w=>mark [PCMDynamicRFull.gate (strip w)]):=by
  have hB:BRep (fun w=>PCMDynamicRFull.gate (strip w)):=
    PCMBooleanComp.boolComp _ _ PCMDynamicRFull.gate_rep PCMStrip.strip_rep
  have hW:WRep (fun w=>[PCMDynamicRFull.gate (strip w)]):=
    PCMNativeComplete.nativeKernels.boolWord _ hB
  exact PCMNormalizeSearch.normalize_WRep hW

#print axioms flag_update
#print axioms tick
#print axioms fixed_source
end ATG.PaperII.PCMRawFrameTallyRun
