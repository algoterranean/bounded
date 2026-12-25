import PaperIIPCMStreaming

/-! Native marker-append kernel from the finite-state transducer compiler.
It appends the logical extra marker at right sentinel, then the genuine
physical terminal output marker on the next step. -/
namespace ATG.PaperII.PCMMarker
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMStreaming
open PCMCutoff (iter)
open PCMIdentity (cfg)

def action (s a : Nat) : Action :=
  if s=1 then ⟨2,1,2⟩
  else if a=3 then ⟨1,1,2⟩
  else ⟨0,2,a⟩

def spec : PCMStreaming.Spec where
  q := 2
  action := action
  pos := by decide
  legal := by
    intro s a hs ha
    unfold action
    split
    · decide
    · split
      · decide
      · exact ⟨by change 0≤3; decide,by change 2<3; decide,by change a<3; omega⟩

theorem start (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 0 0 [])=cfg T 0 1 [] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [action,spec,inputSymbol,moveInput,moveHead,appendAction,cfg]

theorem bit (F : Word) (T i : Nat) (hi : i<F.length) :
    step .search (some (code spec)) F (cfg T 0 (i+1) (F.take i))=
      cfg T 0 (i+2) (F.take (i+1)) := by
  have ha : inputSymbol F (i+1)=bitNat F[i]+1 := by
    simp [inputSymbol,show i+1≤F.length by omega,List.getD_eq_getElem?_getD,hi]
  rw [step_live _ _ _ _ _ _ (by decide),ha]
  cases hb : F[i] <;>
    simp [hb,spec,action,bitNat,moveInput,moveHead,appendAction,cfg,
      Nat.min_eq_right (show i+1≤F.length by omega),List.take_succ_eq_append_getElem,hi]

theorem scan (F : Word) (T i : Nat) (hi:i≤F.length) :
    iter (step .search (some (code spec)) F) (cfg T 0 0 []) (i+1) =
      cfg T 0 (i+1) (F.take i) := by
  induction i with
  | zero => simpa [iter] using start F T
  | succ i ih =>
    rw [iter,ih (by omega)]
    exact bit F T i (by omega)

theorem wall (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 0 (F.length+1) F) =
      cfg T 1 (F.length+1) (mark F) := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,cfg,mark]

theorem finish (F : Word) (T : Nat) :
    step .search (some (code spec)) F (cfg T 1 (F.length+1) (mark F)) =
      cfg T 2 (F.length+1) (mark (mark F)) := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [spec,action,inputSymbol,moveInput,moveHead,appendAction,cfg,mark,List.append_assoc]

theorem final (F : Word) (T : Nat) :
    iter (step .search (some (code spec)) F) (cfg T 0 0 []) (F.length+3) =
      cfg T 2 (F.length+1) (mark (mark F)) := by
  rw [show F.length+3=(F.length+2)+1 by omega,iter,
    show F.length+2=(F.length+1)+1 by omega,iter,scan _ _ _ (by omega),List.take_length,wall,finish]

theorem marker_rep : WRep mark := by
  refine ⟨routine spec 1,fun F => ?_⟩
  apply routine_correct spec 1 F (mark F) (F.length+3) (F.length+1)
  · have h := Nat.le_mul_self (F.length+2)
    rw [show 1+1=2 by decide,pow_two]
    have h' : F.length+3≤(F.length+2)*2 := by omega
    exact Nat.le_trans h' (Nat.mul_le_mul_left _ (by omega))
  · exact final F _

#print axioms marker_rep
end ATG.PaperII.PCMMarker
