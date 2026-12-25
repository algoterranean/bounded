import PaperIIPCMStreaming

/-! Actual total conditional output on unary header bit followed by raw
payload. Wrong/absent header produces the empty raw word, not an
unmarked or accidental payload. The native physical output always
contains the required final marker. -/
namespace ATG.PaperII.PCMGateWord
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMStreaming
open PCMCutoff (iter iter_add)
open PCMIdentity (cfg)

def gateWord : Word→Word
  | true::w=>w
  | _=>[]

def action (s a:Nat) : Action :=
  if s=0 then ⟨1,2,0⟩
  else if s=1 then
    if a=2 then ⟨2,2,0⟩ else ⟨3,1,2⟩
  else
    if a=3 then ⟨3,1,2⟩ else ⟨2,2,a⟩

def spec : PCMStreaming.Spec where
  q:=3
  pos:=by decide
  action:=action
  legal:=by
    intro s a hs ha
    unfold action
    split
    · decide
    · split
      · split <;> decide
      · split
        · decide
        · change 2≤4 ∧ 2<3 ∧ a<3
          omega

theorem start (F:Word) (T:Nat) :
    step .search (some (code spec)) F (cfg T 0 0 [])=cfg T 1 1 [] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [action,spec,inputSymbol,moveInput,moveHead,appendAction,cfg]

theorem empty_stop (T:Nat) :
    step .search (some (code spec)) [] (cfg T 1 1 [])=cfg T 3 1 (mark []) := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [action,spec,inputSymbol,moveInput,moveHead,appendAction,cfg,mark]

theorem false_stop (w:Word) (T:Nat) :
    step .search (some (code spec)) (false::w) (cfg T 1 1 [])=
      cfg T 3 1 (mark []) := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [action,spec,inputSymbol,moveInput,moveHead,appendAction,cfg,mark,bitNat]

theorem true_start (w:Word) (T:Nat) :
    step .search (some (code spec)) (true::w) (cfg T 1 1 [])=
      cfg T 2 2 [] := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [action,spec,inputSymbol,moveInput,moveHead,appendAction,cfg,bitNat]

theorem copy_bit (w:Word) (T i:Nat) (hi:i<w.length) :
    step .search (some (code spec)) (true::w) (cfg T 2 (i+2) (w.take i))=
      cfg T 2 (i+3) (w.take (i+1)) := by
  have ha : inputSymbol (true::w) (i+2)=bitNat w[i]+1 := by
    simp [inputSymbol,show i+1≤w.length by omega,
      List.getD_eq_getElem?_getD,show i+2-1=i+1 by omega,hi]
  rw [step_live _ _ _ _ _ _ (by decide),ha]
  cases hb:w[i] <;>
    simp [hb,spec,action,bitNat,moveInput,moveHead,appendAction,cfg,
      show i+1≤w.length by omega,
      List.take_succ_eq_append_getElem,hi]

theorem copy_iter (w:Word) (T i:Nat) (hi:i≤w.length) :
    iter (step .search (some (code spec)) (true::w)) (cfg T 2 2 []) i=
      cfg T 2 (i+2) (w.take i) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [iter,ih (by omega)]
    exact copy_bit w T i (by omega)

theorem copy_stop (w:Word) (T:Nat) :
    step .search (some (code spec)) (true::w) (cfg T 2 (w.length+2) w)=
      cfg T 3 (w.length+2) (mark w) := by
  rw [step_live _ _ _ _ _ _ (by decide)]
  simp [action,spec,inputSymbol,moveInput,moveHead,appendAction,cfg,mark]

theorem gateWord_rep : WRep gateWord := by
  refine ⟨routine spec 1,?_⟩
  intro F
  cases F with
  | nil=>
    apply routine_correct spec 1 [] [] 2 1
    · decide
    · rw [show (2:Nat)=1+1 by decide,iter,show (1:Nat)=0+1 by decide,iter,iter,start,empty_stop]
      rfl
  | cons b w=>
    cases b
    · apply routine_correct spec 1 (false::w) [] 2 1
      · change 2≤(w.length+3)^2
        rw [pow_two]
        exact (show 2≤w.length+3 by omega).trans (Nat.le_mul_self _)
      · rw [show (2:Nat)=1+1 by decide,iter,show (1:Nat)=0+1 by decide,iter,iter,start,false_stop]
        rfl
    · apply routine_correct spec 1 (true::w) w (w.length+3) (w.length+2)
      · change w.length+3≤(w.length+3)^2
        rw [pow_two]
        exact Nat.le_mul_self _
      · rw [show w.length+3=2+w.length+1 by omega,iter,iter_add]
        -- The clock itself is irrelevant to the streaming states.
        have ha (T:Nat) : iter (step .search (some (code spec)) (true::w)) (cfg T 0 0 []) 2=
          cfg T 2 2 [] := by
          rw [show (2:Nat)=1+1 by decide,iter,show (1:Nat)=0+1 by decide,iter,iter,start,true_start]
        rw [ha,copy_iter _ _ _ le_rfl,List.take_length,copy_stop]
        rfl

#print axioms start
#print axioms empty_stop
#print axioms false_stop
#print axioms true_start
#print axioms copy_bit
#print axioms copy_iter
#print axioms copy_stop
#print axioms gateWord_rep
end ATG.PaperII.PCMGateWord
