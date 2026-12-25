import PaperIITraceInit
/-! Strip only the unused final dummy from a successful linear wire
row. This creates a genuine terminating search subroutine with
unchanged physical transitions and exact original output. -/
set_option maxHeartbeats 3000000
namespace ATG.PaperII.TraceRowRegion
open PaperI.Native PCMSearchTwin PCMNativePhaseList
open PCMClockSplice (Good read_good)
open PCMSearchPhase (run cfg2)
open PCMCutoff (iter iter_add)

theorem offset_positive (ps:List Phase) (hne:ps≠[]):0<offset ps:=by
  cases ps with
  | nil=>contradiction
  | cons p ps=>have:=p.1.pos;simp only [offset];omega

theorem action_legal_short (ps:List Phase) (s a w v:Nat) (hs:s<offset ps) (ha:a<4) (hw:w<3) (hv:v<3):
    LegalAction (offset ps) (action ps s a w v) := by
  induction ps generalizing s with
  | nil=>simp [offset] at hs
  | cons p ps ih=>
    simp only [action]
    split
    · rename_i hl
      obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=phase_legal p _ _ _ _ hl ha hw hv
      exact ⟨by simp only [offset];omega,hi,h1,h2,h3,h4,ho⟩
    · rename_i hl
      have hs':s-p.1.q<offset ps:=by simp only [offset] at hs;omega
      obtain ⟨hd,hi,h1,h2,h3,h4,ho⟩:=ih _ hs'
      simp [shift,LegalAction,offset,hi,h1,h2,h3,h4,ho];omega

def short (ps:List Phase) (hne:ps≠[]):Spec where
  q:=offset ps
  action:=action ps
  pos:=offset_positive ps hne
  legal:=action_legal_short ps

theorem width_short (ps:List Phase):width ps=offset ps+1:=by
  induction ps with
  | nil=>rfl
  | cons p ps ih=>simp [PCMNativePhaseList.width,offset,ih,Nat.add_assoc]

theorem final_action (ps:List Phase) (a w v:Nat):
    action ps (offset ps) a w v=⟨offset ps+1,1,w,1,v,1,0⟩ := by
  have h:=action_append ps [] 0 a w v
  simpa [action,shift] using h

theorem final_step (ps:List Phase) (X:Word) (T h k l:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B):
    (step .search (some (code (spec ps))) X (cfg T (offset ps) h k l A B out)).state=offset ps+1 := by
  have hs:offset ps<(spec ps).q:=by change offset ps<width ps;rw [width_short];omega
  rw [step_live _ _ _ _ _ _ _ _ _ _ hs (read_good _ _ gA) (read_good _ _ gB)]
  change (action ps (offset ps) _ _ _).dest=_
  rw [final_action]

theorem frozen_run (P:Spec) (X:Word) (c:Config) (n:Nat) (hs:P.q≤c.state):run P X c n=c:=by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change step .search (some (code P)) X (run P X c n)=c
    rw [ih]
    exact terminal_frozen hs

theorem prior_live (ps:List Phase) (X:Word) (T s h k l n:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B)
    (he:(run (spec ps) X (cfg T s h k l A B out) n).state=offset ps):
    ∀ j<n,(run (spec ps) X (cfg T s h k l A B out) j).state<offset ps := by
  intro j hj
  let P:=spec ps
  let c:=cfg T s h k l A B out
  obtain ⟨v,x,k',l',C,D,o,hr,gC,gD⟩:=PCMSearchPhase.shape P X T s h k l A B out j gA gB
  change (run P X c j).state<offset ps
  rw [hr];change v<offset ps
  by_contra hn
  have hq:P.q=offset ps+1:=width_short ps
  by_cases hV:v=offset ps
  · subst v
    have ht:(run P X c (j+1)).state=P.q:=by
      change (step .search (some (code P)) X (run P X c j)).state=P.q
      rw [hr,hq]
      exact final_step _ _ _ _ _ _ _ _ _ gC gD
    have hf:=frozen_run P X (run P X c (j+1)) (n-(j+1)) (by omega)
    change (run P X c n).state=offset ps at he
    unfold run at he
    rw [show n=j+1+(n-(j+1)) by omega,iter_add] at he
    change (run P X (run P X c (j+1)) (n-(j+1))).state=offset ps at he
    rw [hf,ht,hq] at he
    omega
  · have hterm:P.q≤(run P X c j).state:=by rw [hr];change P.q≤v;omega
    have hf:=frozen_run P X (run P X c j) (n-j) hterm
    change (run P X c n).state=offset ps at he
    unfold run at he
    rw [show n=j+(n-j) by omega,iter_add] at he
    change (run P X (run P X c j) (n-j)).state=offset ps at he
    rw [hf,hr] at he
    exact hV he

theorem same_run (ps:List Phase) (hne:ps≠[]) (X:Word) (T s h k l n:Nat) (A B:List Nat) (out:Word)
    (gA:Good A) (gB:Good B)
    (safe:∀ j<n,(run (spec ps) X (cfg T s h k l A B out) j).state<offset ps):
    run (short ps hne) X (cfg T s h k l A B out) n=run (spec ps) X (cfg T s h k l A B out) n := by
  induction n with
  | zero=>rfl
  | succ n ih=>
    change step .search (some (code (short ps hne))) X (run (short ps hne) X (cfg T s h k l A B out) n)=_
    rw [ih (fun j hj=>safe j (by omega))]
    obtain ⟨v,x,k',l',C,D,o,hr,gC,gD⟩:=PCMSearchPhase.shape (spec ps) X T s h k l A B out n gA gB
    have hh:=safe n (by omega)
    rw [hr] at hh
    change v<offset ps at hh
    change step .search (some (code (short ps hne))) X (run (spec ps) X (cfg T s h k l A B out) n)=
      step .search (some (code (spec ps))) X (run (spec ps) X (cfg T s h k l A B out) n)
    rw [hr,step_live _ _ _ _ _ _ _ _ _ _ hh (read_good _ _ gC) (read_good _ _ gD),
      step_live _ _ _ _ _ _ _ _ _ _ (show v<(spec ps).q by change v<width ps;rw [width_short];omega) (read_good _ _ gC) (read_good _ _ gD)]
    rfl

theorem endpoint (ps:List Phase) (hne:ps≠[]) (M:Bool) (X:Word) (T h k l n y m r:Nat)
    (A B C D:List Nat) (out out':Word) (gA:Good A) (gB:Good B)
    (hr:run (spec ps) X (cfg2 M T 0 h k l A B out) n=cfg2 M T (offset ps) y m r C D out'):
    run (short ps hne) X (cfg2 M T 0 h k l A B out) n=cfg2 M T (offset ps) y m r C D out' := by
  cases M <;> simp only [cfg2,Bool.false_eq_true,if_false,if_true] at *
  · rw [same_run _ _ _ _ _ _ _ _ _ _ _ _ gA gB]
    · exact hr
    · apply prior_live _ _ _ _ _ _ _ _ _ _ _ gA gB
      rw [hr];rfl
  · rw [same_run _ _ _ _ _ _ _ _ _ _ _ _ gB gA]
    · exact hr
    · apply prior_live _ _ _ _ _ _ _ _ _ _ _ gB gA
      rw [hr];rfl
#print axioms offset_positive
#print axioms action_legal_short
#print axioms width_short
#print axioms final_action
#print axioms final_step
#print axioms frozen_run
#print axioms prior_live
#print axioms same_run
#print axioms endpoint
end ATG.PaperII.TraceRowRegion
