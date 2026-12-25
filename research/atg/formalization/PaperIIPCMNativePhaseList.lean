import PaperIIPCMCompositionPhases

/-! Actual finite native search phase list compiler. The list is a
fixed finite transition-table construction, never an interpreted
runtime array. Each phase has its fixed tape orientation. Offsets
map its accepting terminal to the next phase's initial live state.
The linked native machine retains genuine append-only output and
physical tape data at every handoff. -/
namespace ATG.PaperII.PCMNativePhaseList
open PaperI.Native PCMSearchTwin
open PCMClockSplice (Good)
open PCMSearchPhase (RuleAt embed cfg2 lift run)
open PCMCutoff (iter iter_add)

abbrev Phase := Spec × Bool

def width : List Phase→Nat
  | []=>1
  | p::ps=>p.1.q+width ps

def phaseAction (p : Phase) (s a w v : Nat) : Action :=
  if p.2 then embed true 0 (p.1.action s a v w) else embed false 0 (p.1.action s a w v)

def shift (o : Nat) (r : Action) : Action :=
  ⟨o+r.dest,r.inputMove,r.write,r.workMove,r.write2,r.workMove2,r.out⟩

def action : List Phase→Nat→Nat→Nat→Nat→Action
  | [],_,_,w,v=>⟨1,1,w,1,v,1,0⟩
  | p::ps,s,a,w,v=>if s<p.1.q then phaseAction p s a w v else shift p.1.q (action ps (s-p.1.q) a w v)

def LegalAction (q : Nat) (r : Action) : Prop :=
  r.dest≤q+1 ∧ r.inputMove<3 ∧ r.write<3 ∧ r.workMove<3 ∧ r.write2<3 ∧ r.workMove2<3 ∧ r.out<3

theorem phase_legal (p : Phase) (s a w v : Nat) (hs:s<p.1.q) (ha:a<4) (hw:w<3) (hv:v<3) :
    LegalAction p.1.q (phaseAction p s a w v) := by
  cases hm:p.2 with
  | false =>
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=p.1.legal s a w v hs ha hw hv
    simp [phaseAction,hm,embed,LegalAction,hd,hi,h1,h2,h3,h4,ho]
  | true =>
    obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=p.1.legal s a v w hs ha hv hw
    simp [phaseAction,hm,embed,LegalAction,hd,hi,h1,h2,h3,h4,ho]

theorem action_legal (ps : List Phase) (s a w v : Nat) (hs:s<width ps) (ha:a<4) (hw:w<3) (hv:v<3) :
    LegalAction (width ps) (action ps s a w v) := by
  induction ps generalizing s with
  | nil=>simp [width,action,LegalAction,hw,hv]
  | cons p ps ih=>
    simp only [action]
    split
    · rename_i hl
      obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=phase_legal p _ _ _ _ hl ha hw hv
      exact ⟨by simp only [width];omega,hi,h1,h2,h3,h4,ho⟩
    · rename_i hl
      have hS:s-p.1.q<width ps:=by simp only [width] at hs;omega
      obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=ih _ hS
      simp [shift,LegalAction,width,hi,h1,h2,h3,h4,ho];omega

theorem width_pos (ps : List Phase) : 0<width ps := by
  cases ps with
  | nil=>decide
  | cons p ps=>have:=p.1.pos; simp only [width];omega

def spec (ps : List Phase) : Spec where
  q:=width ps
  action:=action ps
  pos:=width_pos ps
  legal:=action_legal ps

def offset : List Phase→Nat
  | []=>0
  | p::ps=>p.1.q+offset ps

theorem width_append (ps qs : List Phase) : width (ps++qs)=offset ps+width qs := by
  induction ps with
  | nil=>simp [offset]
  | cons p ps ih=>simp [width,offset,ih,Nat.add_assoc]

theorem shift_zero (r : Action) : shift 0 r=r:=by cases r;simp [shift]
theorem shift_add (a b : Nat) (r : Action) : shift a (shift b r)=shift (a+b) r:=by cases r;simp [shift,Nat.add_assoc]
theorem shift_embed (M : Bool) (o : Nat) (r : Action) :
    shift o (embed M 0 r)=embed M o r := by cases M <;> cases r <;> simp [shift,embed]

theorem action_append (ps qs : List Phase) (s a w v : Nat) :
    action (ps++qs) (offset ps+s) a w v=shift (offset ps) (action qs s a w v) := by
  induction ps with
  | nil=>simp [offset,shift_zero]
  | cons p ps ih=>
    have h:¬offset (p::ps)+s<p.1.q:=by simp only [offset];omega
    have he:offset (p::ps)+s-p.1.q=offset ps+s:=by simp only [offset];omega
    simp only [List.cons_append,action,if_neg h,he]
    rw [ih,shift_add]
    rfl

theorem phase_at (pre : List Phase) (p : Phase) (post : List Phase) :
    RuleAt (spec (pre++p::post)) p.1 p.2 (offset pre) := by
  refine ⟨by change offset pre+p.1.q≤width (pre++p::post);rw [width_append,width];omega,?_⟩
  intro s a w v hs ha hw hv
  change (if p.2 then action (pre++p::post) (offset pre+s) a v w else action (pre++p::post) (offset pre+s) a w v)=_
  rw [action_append,action_append]
  simp only [action,hs,if_true]
  cases hm:p.2 <;> simp [phaseAction,hm,shift_embed]

theorem offset_append (pre post : List Phase) : offset (pre++post)=offset pre+offset post := by
  induction pre with
  | nil=>simp [offset]
  | cons p ps ih=>simp [offset,ih,Nat.add_assoc]

theorem transfer (pre : List Phase) (p : Phase) (post : List Phase)
    (F : Word) (T h k l n y m r : Nat) (A B C D : List Nat) (out out' : Word)
    (gA:Good A) (gB:Good B)
    (hr:run p.1 F (cfg T 0 h k l A B out) n=cfg T p.1.q y m r C D out') :
    ∃ t≤n,iter (step .search (some (code (spec (pre++p::post)))) F)
      (cfg2 p.2 T (offset pre) h k l A B out) t=
      cfg2 p.2 T (offset (pre++[p])) y m r C D out' := by
  have ht:p.1.q≤(run p.1 F (cfg T 0 h k l A B out) n).state:=by rw [hr];exact Nat.le_refl _
  obtain ⟨t,ht,he⟩:=PCMSearchPhase.until_terminal (spec (pre++p::post)) p.1 p.2 (offset pre)
    (phase_at pre p post) F T 0 h k l A B out gA gB n ht
  rw [hr,PCMSearchPhase.lift_cfg] at he
  have hOffset:offset (pre++[p])=offset pre+p.1.q:=by rw [offset_append];simp [offset]
  refine ⟨t,ht,?_⟩
  simpa [hOffset] using he

#print axioms phase_at
#print axioms transfer
end ATG.PaperII.PCMNativePhaseList
