import PaperIITraceRowRegion
/-! Concrete finite table dispatch for all source states, row regions and
true source simulator. A row end uses the physical timer. Commit states
route to the next row rather than running a second source transition;
terminal source rows are repeated with no source editing. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceDispatch
open PaperI.Native PCMSearchTwin
open PCMNativePhaseList (shift LegalAction)
open PCMSearchPhase (embed RuleAt)
open PCMSourceSimulator (readBase rowBase sourceRow)
open PCMPreCommit (isCommit)
abbrev Source:=PCMDecisionFull.Spec

structure Plan where
  P:Source
  init:Spec
  row:Nat→Spec
  W:Nat
  row_width:∀ s,(row s).q=W
  M:Bool

def start (p:Plan) (s:Nat):Nat:=p.init.q+s*(p.W+1)
def sim (p:Plan):Nat:=start p (p.P.q+2)
def Q (p:Plan):Nat:=sim p+(PCMPreCommit.spec p.P).q

def fork (p:Plan) (s w v:Nat):Action:=
  if v=0 then ⟨Q p,1,w,1,v,1,0⟩
  else if s<p.P.q then ⟨sim p+readBase s,1,w,1,v,1,0⟩
  else ⟨start p (min s (p.P.q+1)),1,w,1,v,2,0⟩

def simulate (p:Plan) (s a w v:Nat):Action:=
  if isCommit p.P s then
    let r:=(s-PCMSourceSimulator.limit p.P)/PCMSourceSimulator.rowWidth
    let R:=sourceRow p.P r
    ⟨start p (min R.dest (p.P.q+1)),R.inputMove,w,1,v,2,0⟩
  else shift (sim p) ((PCMCompositionPhases.silentCounter (PCMPreCommit.spec p.P)).action s a w v)

def action (p:Plan) (s a w v:Nat):Action:=
  if s<p.init.q then p.init.action s a w v
  else if s<sim p then
    let i:=(s-p.init.q)/(p.W+1)
    let j:=(s-p.init.q)%(p.W+1)
    if j<p.W then shift (start p i) ((p.row i).action j a w v)
    else if p.M then embed true 0 (fork p i v w) else fork p i w v
  else
    let j:=s-sim p
    if p.M then embed true 0 (simulate p j a v w) else simulate p j a w v

theorem start_mono (p:Plan) {s t:Nat} (h:s≤t):start p s≤start p t:=by
  unfold start
  have hm:=Nat.mul_le_mul_right (p.W+1) h
  omega

theorem start_strict (p:Plan) {s t:Nat} (h:s<t):start p s+p.W+1≤start p t:=by
  have hm:=start_mono p (show s+1≤t by omega)
  simp only [start,Nat.add_mul,Nat.one_mul] at hm ⊢
  omega

theorem fork_legal (p:Plan) (s w v:Nat) (hw:w<3) (hv:v<3):LegalAction (Q p) (fork p s w v):=by
  unfold fork LegalAction
  split
  · simp [hw,hv]
  · split
    · rename_i hs
      have hh:readBase s≤(PCMPreCommit.spec p.P).q:=by
        change readBase s≤PCMSourceSimulator.q p.P
        unfold PCMSourceSimulator.q rowBase PCMSourceSimulator.limit readBase
        have h:=Nat.mul_le_mul_left PCMSourceSimulator.readWidth (show s≤p.P.q by omega)
        omega
      simp [hw,hv,Q];omega
    · have hh:=start_mono p (show min s (p.P.q+1)≤p.P.q+2 by omega)
      change start p (min s (p.P.q+1))≤sim p at hh
      simp [hw,hv,Q];omega

theorem simulate_legal (p:Plan) (s a w v:Nat) (hs:s<(PCMPreCommit.spec p.P).q) (ha:a<4) (hw:w<3) (hv:v<3):
    LegalAction (Q p) (simulate p s a w v):=by
  unfold simulate
  split
  · rename_i hc
    let r:=(s-PCMSourceSimulator.limit p.P)/PCMSourceSimulator.rowWidth
    have hr:r<972*p.P.q:=by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0<PCMSourceSimulator.rowWidth)).2
      change s-PCMSourceSimulator.limit p.P<972*p.P.q*PCMSourceSimulator.rowWidth
      change s<PCMSourceSimulator.q p.P at hs
      unfold PCMSourceSimulator.q rowBase at hs
      rw [Nat.mul_comm]
      have hp:=p.P.pos
      unfold PCMSourceSimulator.rowWidth at *
      omega
    have hi:=(PCMSourceSimulator.sourceRow_legal p.P r hr).2.1
    have hh:=start_mono p (show min (sourceRow p.P r).dest (p.P.q+1)≤p.P.q+2 by omega)
    change start p (min (sourceRow p.P r).dest (p.P.q+1))≤sim p at hh
    change LegalAction (Q p) ⟨start p (min (sourceRow p.P r).dest (p.P.q+1)),(sourceRow p.P r).inputMove,w,1,v,2,0⟩
    simp only [LegalAction]
    exact ⟨by unfold Q;omega,hi,hw,by decide,hv,by decide,by decide⟩
  · obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=(PCMCompositionPhases.silentCounter (PCMPreCommit.spec p.P)).legal s a w v hs ha hw hv
    change ((PCMCompositionPhases.silentCounter (PCMPreCommit.spec p.P)).action s a w v).dest≤(PCMPreCommit.spec p.P).q+1 at hd
    exact ⟨by change sim p+_≤Q p+1;unfold Q;omega,hi,h1,h2,h3,h4,ho⟩

theorem swap_legal (q:Nat) (r:Action) (h:LegalAction q r):LegalAction q (embed true 0 r):=by
  obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=h
  exact ⟨by simpa [embed] using hd,hi,h3,h4,h1,h2,ho⟩

theorem action_legal (p:Plan) (s a w v:Nat) (hs:s<Q p) (ha:a<4) (hw:w<3) (hv:v<3):
    LegalAction (Q p) (action p s a w v):=by
  unfold action
  split
  · rename_i hI
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=p.init.legal s a w v hI ha hw hv
    have h:=start_mono p (show 0≤p.P.q+2 by omega)
    change start p 0≤sim p at h
    simp [start] at h
    exact ⟨by unfold Q;omega,hi,h1,h2,h3,h4,ho⟩
  · rename_i hI
    split
    · rename_i hS
      let i:=(s-p.init.q)/(p.W+1)
      let j:=(s-p.init.q)%(p.W+1)
      have hi:i<p.P.q+2:=by
        apply (Nat.div_lt_iff_lt_mul (by omega : 0<p.W+1)).2
        change s-p.init.q<(p.P.q+2)*(p.W+1)
        unfold sim start at hS
        omega
      change LegalAction (Q p) (if j<p.W then shift (start p i) ((p.row i).action j a w v) else if p.M then embed true 0 (fork p i v w) else fork p i w v)
      split
      · rename_i hj
        have hj':j<(p.row i).q:=by rw [p.row_width];exact hj
        obtain ⟨hd,ha',h1,h2,h3,h4,ho⟩:=(p.row i).legal j a w v hj' ha hw hv
        rw [p.row_width] at hd
        have h:=start_strict p hi
        change start p i+p.W+1≤sim p at h
        exact ⟨by change start p i+_≤Q p+1;unfold Q;omega,ha',h1,h2,h3,h4,ho⟩
      · split
        · exact swap_legal _ _ (fork_legal p i v w hv hw)
        · exact fork_legal p i w v hw hv
    · rename_i hS
      have hj:s-sim p<(PCMPreCommit.spec p.P).q:=by unfold Q at hs;omega
      split
      · exact swap_legal _ _ (simulate_legal p _ _ _ _ hj ha hv hw)
      · exact simulate_legal p _ _ _ _ hj ha hw hv

def spec (p:Plan):Spec where
  q:=Q p
  action:=action p
  pos:=by unfold Q sim start;have:=p.init.pos;omega
  legal:=action_legal p

theorem row_at (p:Plan) (i:Nat) (hi:i<p.P.q+2):RuleAt (spec p) (p.row i) false (start p i) := by
  have h:=start_strict p hi
  change start p i+p.W+1≤sim p at h
  refine ⟨by change start p i+(p.row i).q≤Q p;rw [p.row_width];unfold Q;omega,?_⟩
  intro j a w v hj ha hw hv
  rw [p.row_width] at hj
  have h0:¬start p i+j<p.init.q:=by unfold start;omega
  have h1:start p i+j<sim p:=by omega
  have he:start p i+j-p.init.q=j+i*(p.W+1):=by unfold start;omega
  have hdiv:(j+i*(p.W+1))/(p.W+1)=i:=by
    rw [Nat.mul_comm i (p.W+1),Nat.add_mul_div_left _ _ (by omega)]
    rw [Nat.div_eq_of_lt (by omega),Nat.zero_add]
  have hmod:(j+i*(p.W+1))%(p.W+1)=j:=by
    rw [Nat.mul_comm i (p.W+1),Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]
  simp [spec,action,h0,h1,he,hdiv,hmod,hj,shift,embed]

theorem init_at (p:Plan):RuleAt (spec p) p.init false 0:=by
  have h:=start_mono p (show 0≤p.P.q+2 by omega)
  change start p 0≤sim p at h
  simp [start] at h
  refine ⟨by change 0+p.init.q≤Q p;unfold Q;omega,?_⟩
  intro s a w v hs ha hw hv
  simp [spec,action,hs,embed]
#print axioms start_mono
#print axioms start_strict
#print axioms fork_legal
#print axioms simulate_legal
#print axioms swap_legal
#print axioms action_legal
#print axioms row_at
#print axioms init_at
end ATG.PaperII.TraceDispatch
