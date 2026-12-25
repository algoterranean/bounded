import PaperIIPCMClosure
import PaperIILoader

/-! Actual native unary cutoff and constant-true decisions, ordinary
degree one. The comparator uses physical input bits and the real right
sentinel, not a built-in input length primitive. Rejection/acceptance
both occur within the exact m+2 clock. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.PCMCutoff
open PaperI.Native ATG.PaperII.Loader
open PCMEnum PCMClocked PCMClosure

def q (n : Nat) : Nat := n+2
def actions (mv : Nat) : List Nat := [0,0,0,0,0,mv,1,1,1,1,1]

def row (n s a : Nat) : Row :=
  if a=3 then ⟨q n+1,actions 1⟩
  else if s=n+1 then ⟨q n,actions 1⟩
  else ⟨s+1,actions 2⟩

def code (n : Nat) : Code :=
  ⟨q n,(List.range (q n*972)).map fun j => row n (j/972) ((j%972)/243)⟩

theorem row_legal (n s a : Nat) (hs : s<q n) : rowOK .decision (q n) (row n s a)=true := by
  unfold row
  split
  · apply (rowOK_iff _ _ _).mpr
    simp [actions,fields]
  · split
    · apply (rowOK_iff _ _ _).mpr
      simp [actions,fields]
    · apply (rowOK_iff _ _ _).mpr
      simp [actions,fields]
      omega

theorem code_legal (n : Nat) : Legal .decision (code n) := by
  refine ⟨by simp [code,q],by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
  exact row_legal n _ _ ((Nat.div_lt_iff_lt_mul (by decide : 0<972)).mpr (List.mem_range.mp hj))

def cfg (T s h : Nat) : Config :=
  ⟨s,h,List.replicate 5 0,List.replicate 5 (List.replicate (T+1) 0),[]⟩

theorem initial_cfg (n T : Nat) : initial .decision (some (code n)) T = cfg T 0 0 := by
  have h := code_legal n
  have hne : (code n).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro he
    have hl := h.2.1
    rw [he] at hl
    simp [decision_scans] at hl
    have hp := h.1
    omega
  simp [initial,hne,cfg,tapes]

theorem scanned_cfg (T s h : Nat) : scannedWork .decision (cfg T s h) = [0,0,0,0,0] := by
  simp [scannedWork,cfg,tapes,List.range_succ,List.replicate_succ]

theorem actual_row (n T s h : Nat) (F : Word) (hs : s<q n) :
    actualRule .decision (code n) F (cfg T s h) = row n s (inputSymbol F h) := by
  rw [actualRule,scanned_cfg]
  let a := inputSymbol F h
  have ha : a<4 := inputSymbol_bound _ _
  have hidx : s*972+a*243 < q n*972 := by omega
  simp only [cfg,rowIndex,decision_scans,scanCode,List.foldl_cons,List.foldl_nil,Nat.add_zero] at *
  have hmul : 3*(3*(3*(3*(3*a))))=a*243 := by omega
  rw [show 3*(3*(3*(3*(3*(inputSymbol F h)))))=a*243 by omega]
  change (List.map (fun j=>row n (j/972) (j%972/243)) (List.range (q n*972))).getD
    (s*972+a*243) _ = _
  have hdiv : (s*972+a*243)/972=s := by omega
  have hmod : (s*972+a*243)%972/243=a := by omega
  simp [List.getD_eq_getElem?_getD,List.getElem?_range hidx,hdiv,a]
  have he : inputSymbol F h * 243 % 972 / 243 = inputSymbol F h := by
    have hh := inputSymbol_bound F h
    omega
  rw [he]

theorem apply (F : Word) (T s h dest mv : Nat) :
    applyRow .decision F (cfg T s h) ⟨dest,actions mv⟩ =
      cfg T dest (moveInput F.length h mv) := by
  simp [applyRow,cfg,actions,tapes,List.range_succ,List.replicate_succ,
    appendAction,moveHead]

theorem read_live (m h : Nat) (hh : h≤m) : inputSymbol (List.replicate m true) h ≠ 3 := by
  unfold inputSymbol
  split
  · decide
  · simp [hh,bitNat]
    split <;> decide

theorem read_wall (m : Nat) : inputSymbol (List.replicate m true) (m+1) = 3 := by
  simp [inputSymbol]

theorem advance (n m T s : Nat) (hs : s<n+1) (hm : s≤m) :
    step .decision (some (code n)) (List.replicate m true) (cfg T s s) =
      cfg T (s+1) (s+1) := by
  have hq : s<q n := by unfold q; omega
  change (if s<q n then applyRow .decision _ _ (actualRule .decision _ _ _) else _) = _
  rw [if_pos hq,actual_row _ _ _ _ _ hq,row,if_neg (read_live m s hm),if_neg (by omega),apply]
  simp [moveInput,moveHead,Nat.min_eq_right hm]

theorem accept (n m T : Nat) (hn : n<m) :
    step .decision (some (code n)) (List.replicate m true) (cfg T (n+1) (n+1)) =
      cfg T (q n) (n+1) := by
  have hq : n+1<q n := by unfold q; omega
  change (if n+1<q n then applyRow .decision _ _ (actualRule .decision _ _ _) else _) = _
  rw [if_pos hq,actual_row _ _ _ _ _ hq,row,if_neg (read_live m (n+1) (by omega)),if_pos rfl,apply]
  simp [moveInput,moveHead,Nat.min_eq_right (by omega : n≤m)]

theorem reject (n m T : Nat) (hm : m≤n) :
    step .decision (some (code n)) (List.replicate m true) (cfg T (m+1) (m+1)) =
      cfg T (q n+1) (m+1) := by
  have hq : m+1<q n := by unfold q; omega
  change (if m+1<q n then applyRow .decision _ _ (actualRule .decision _ _ _) else _) = _
  rw [if_pos hq,actual_row _ _ _ _ _ hq,row,if_pos (read_wall m),apply]
  simp [moveInput,moveHead]

def iter (f : Config→Config) (c : Config) : Nat→Config
  | 0 => c
  | t+1 => f (iter f c t)

theorem iter_shift (f : Config→Config) (c : Config) (t : Nat) :
    iter f c (t+1) = iter f (f c) t := by
  induction t with
  | zero => rfl
  | succ t ih => exact congrArg f ih

theorem iter_chain (f : Config→Config) (c : Config) (t : Nat) :
    iter f c t = (makeChain f c t).getD t c := by
  induction t generalizing c with
  | zero => rfl
  | succ t ih =>
    rw [iter_shift,ih]
    change (makeChain f (f c) t).getD t (f c) = (makeChain f (f c) t).getD t c
    rw [makeChain_getD_at _ _ c _ _ (Nat.le_refl _)]

theorem iter_live (n m T s : Nat) (hs : s≤n+1) (hm : s≤m+1) :
    iter (step .decision (some (code n)) (List.replicate m true))
      (cfg T 0 0) s = cfg T s s := by
  induction s with
  | zero => rfl
  | succ s ih =>
    rw [iter,ih (by omega) (by omega)]
    exact advance n m T s (by omega) (by omega)

theorem iter_add (f : Config→Config) (c : Config) (a b : Nat) :
    iter f c (a+b) = iter f (iter f c a) b := by
  induction b with
  | zero => rfl
  | succ b ih => exact congrArg f ih

theorem iter_terminal (n m T s h : Nat) (hs : q n≤s) (t : Nat) :
    iter (step .decision (some (code n)) (List.replicate m true)) (cfg T s h) t = cfg T s h := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [iter,ih]
    simp [step,code,cfg,q] at hs ⊢
    omega

theorem cutoff_final (n m T : Nat) :
    (iter (step .decision (some (code n)) (List.replicate m true))
        (cfg T 0 0) (m+2)).state = if n<m then q n else q n+1 := by
  by_cases hm : n<m
  · rw [if_pos hm,show m+2=(n+2)+(m-n) by omega,iter_add,iter,
      iter_live n m T (n+1) (by omega) (by omega),accept n m T hm,
      iter_terminal n m T _ _ (by omega)]
    rfl
  · rw [if_neg hm,iter,iter_live n m T (m+1) (by omega) (by omega),
      reject n m T (by omega)]
    rfl

def cutoffRoutine (n : Nat) : Routine := ⟨markedCode .decision (code n),[]⟩

theorem cutoff_correct (n m : Nat) :
    decisionValue (cutoffRoutine n) (PCMBatch.unaryInput m) = true ↔ n<m := by
  have hp : parseMarked .decision (cutoffRoutine n).code=some (code n) :=
    serialize_exact .decision (code n) (code_legal n)
  have hh := cutoff_final n m (m+2)
  rw [iter_chain] at hh
  have hp' : parseMarked .decision (markedCode .decision (code n))=some (code n) := hp
  simp [decisionValue,actualLast,hp',PCMBatch.unaryInput,unmark_mark,
    cutoffRoutine,Routine.degree,Bind.bind,Option.bind,initial_cfg]
  change ((makeChain (step .decision (some (code n)) (List.replicate m true))
    (cfg (m+2) 0 0) (m+2)).getD (m+2) (cfg (m+2) 0 0)).state = q n ↔ n<m
  rw [hh]
  by_cases hm : n<m <;> simp [hm]

theorem native_cutoff_P (n : Nat) : PS (fun m => n<m) :=
  ⟨cutoffRoutine n,cutoff_correct n⟩

#print axioms code_legal
#print axioms cutoff_final
#print axioms cutoff_correct
#print axioms native_cutoff_P
end ATG.PaperII.PCMCutoff
