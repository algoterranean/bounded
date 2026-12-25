import PaperIIPCMFullClockWrapper

/-! Decode any genuine legal native decision table into the full
action spec. The generated table is exactly the original row list;
therefore arbitrary valid routine descriptors fall under the full
clock-preserving wrapper rather than a restricted descriptor family. -/
namespace ATG.PaperII.PCMFullDecode
open PaperI.Native PCMDecisionFull PCMEnum PCMClocked
open ATG.PaperII.Loader

def rawRow (C : Code) (s a w v x y z : Nat) : Row :=
  C.rows.getD (s*972+(a*243+w*81+v*27+x*9+y*3+z)) ⟨0,[]⟩

def act (C : Code) (s a w v x y z : Nat) : Action :=
  let r:=rawRow C s a w v x y z
  ⟨r.dest,r.actions.getD 5 0,r.actions.getD 0 0,r.actions.getD 6 0,
    r.actions.getD 1 0,r.actions.getD 7 0,r.actions.getD 2 0,r.actions.getD 8 0,
    r.actions.getD 3 0,r.actions.getD 9 0,r.actions.getD 4 0,r.actions.getD 10 0⟩

theorem raw_legal (C : Code) (hC:Legal .decision C)
    (s a w v x y z : Nat) (hs:s<C.q) (ha:a<4) (hw:w<3) (hv:v<3) (hx:x<3) (hy:y<3) (hz:z<3) :
    let r:=rawRow C s a w v x y z
    r.dest≤C.q+1 ∧ r.actions.length=11 ∧ ∀ u∈r.actions,u<3 := by
  have hi:s*972+(a*243+w*81+v*27+x*9+y*3+z)<C.rows.length := by
    rw [hC.2.1,decision_scans];omega
  have hm:rawRow C s a w v x y z∈C.rows := by
    unfold rawRow
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi];simp
  have h:= (rowOK_iff .decision C.q _).mp (hC.2.2 _ hm)
  simpa [fields,tapes] using h

def decode (C : Code) (hC:Legal .decision C) : PCMDecisionFull.Spec where
  q:=C.q
  action:=act C
  pos:=hC.1
  legal:=by
    intro s a w v x y z hs ha hw hv hx hy hz
    obtain ⟨hd,hl,hall⟩:=raw_legal C hC s a w v x y z hs ha hw hv hx hy hz
    have hb : ∀ i<11,(rawRow C s a w v x y z).actions.getD i 0<3 := by
      intro i hi
      exact hall _ (PaperI.Native.getD_mem (by omega : i<(rawRow C s a w v x y z).actions.length))
    exact ⟨hd,hb 5 (by decide),hb 0 (by decide),hb 6 (by decide),hb 1 (by decide),
      hb 7 (by decide),hb 2 (by decide),hb 8 (by decide),hb 3 (by decide),hb 9 (by decide),hb 4 (by decide),hb 10 (by decide)⟩

theorem row_exact (C : Code) (hC:Legal .decision C) (s a w v x y z : Nat)
    (hs:s<C.q) (ha:a<4) (hw:w<3) (hv:v<3) (hx:x<3) (hy:y<3) (hz:z<3) :
    row (decode C hC) s a w v x y z=rawRow C s a w v x y z := by
  have hl:(rawRow C s a w v x y z).actions.length=11 :=
    (raw_legal C hC s a w v x y z hs ha hw hv hx hy hz).2.1
  let r:=rawRow C s a w v x y z
  change ⟨r.dest,[r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 0,
    r.actions.getD 3 0,r.actions.getD 4 0,r.actions.getD 5 0,r.actions.getD 6 0,
    r.actions.getD 7 0,r.actions.getD 8 0,r.actions.getD 9 0,r.actions.getD 10 0]⟩=r
  have he : [r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 0,
    r.actions.getD 3 0,r.actions.getD 4 0,r.actions.getD 5 0,r.actions.getD 6 0,
    r.actions.getD 7 0,r.actions.getD 8 0,r.actions.getD 9 0,r.actions.getD 10 0]=r.actions := by
    apply List.ext_getElem
    · exact hl.symm
    · intro i hi hi'
      simp only [List.length_cons,List.length_nil] at hi
      have hi0 : i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 ∨ i=8 ∨ i=9 ∨ i=10 := by omega
      rcases hi0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi']
  rw [he]

theorem code_exact (C : Code) (hC:Legal .decision C) :
    code (decode C hC)=C := by
  cases C with
  | mk q rows =>
    have hl:rows.length=q*972:=by have:=hC.2.1;simpa [decision_scans] using this
    change Code.mk q _=Code.mk q rows
    apply congrArg (Code.mk q)
    apply List.ext_getElem
    · simp [decode,hl]
    · intro j hj hj'
      have hjq:j<q*972:=by omega
      have hs:j/972<q:=by omega
      have hj'':j<(List.range (q*972)).length:=by simp;omega
      change ((List.range (q*972)).map (fun j=>row (decode ⟨q,rows⟩ hC) (j/972) (j%972/243)
        (j%243/81) (j%81/27) (j%27/9) (j%9/3) (j%3)))[j]=rows[j]
      simp only [List.getElem_map,List.getElem_range]
      rw [row_exact _ _ _ _ _ _ _ _ _ hs (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)]
      unfold rawRow
      change rows.getD (j/972*972+(j%972/243*243+j%243/81*81+j%81/27*27+j%27/9*9+j%9/3*3+j%3)) _=_
      have he:j/972*972+(j%972/243*243+j%243/81*81+j%81/27*27+j%27/9*9+j%9/3*3+j%3)=j:=by omega
      rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj'];rfl

theorem parsed_legal {E : Word} {C : Code} (h:parseMarked .decision E=some C) :
    Legal .decision C := by
  obtain ⟨body,he,hq,hl,hr,ha⟩:=parseMarked_exact h
  exact ⟨hq,(parseMarked_rows h).1,ha⟩

def noSpec : PCMDecisionFull.Spec where
  q:=1
  action:=fun _ _ w v x y z=>⟨2,1,w,1,v,1,x,1,y,1,z,1⟩
  pos:=by decide
  legal:=by intro s a w v x y z hs ha hw hv hx hy hz; simp [hw,hv,hx,hy,hz]

theorem immediate_reject_value (P : PCMDecisionFull.Spec)
    (hP : ∀ a w v x y z, (P.action 0 a w v x y z).dest=P.q+1)
    (F : Word) :
    decisionValue (PCMFullClockWrapper.routine P 0) (mark F)=false := by
  let T:=F.length+2
  let C:=code P
  let f:=step .decision (some C) F
  let c0:=initial .decision (some C) T
  let z:=f c0
  have hz:z.state=P.q+1:=by
    change (step .decision (some (code P)) F (initial .decision (some (code P)) T)).state=P.q+1
    rw [initial_cfg,step_live _ _ _ _ _ _ _ _ _ _ _ _ _ _ P.pos (by simp) (by simp) (by simp) (by simp) (by simp)]
    exact hP _ _ _ _ _ _
  have hterm:C.q≤z.state:=by rw [hz]; change P.q≤P.q+1; omega
  have hr:∀ k, PCMCutoff.iter f z k=z:=by
    intro k
    induction k with
    | zero=>rfl
    | succ k ih=>rw [PCMCutoff.iter,ih];exact terminal_frozen hterm
  have he:PCMCutoff.iter f c0 T=z:=by
    conv_lhs => arg 3; rw [show T=1+(T-1) by dsimp [T];omega]
    rw [PCMCutoff.iter_add]
    exact hr _
  rw [PCMCutoff.iter_chain] at he
  unfold decisionValue PCMFullClockWrapper.routine Routine.degree actualLast
  rw [serialize_exact _ _ (code_legal P)]
  simp only [List.length_replicate,Nat.zero_add,unmark_mark,Bind.bind,Option.bind,Nat.pow_one]
  change (((makeChain f c0 T).getD T c0).state == C.q) = false
  rw [he,hz,beq_eq_false_iff_ne]
  change P.q+1≠P.q
  omega

theorem no_value (F : Word) :
    decisionValue (PCMFullClockWrapper.routine noSpec 0) (mark F)=false :=
  immediate_reject_value noSpec (fun _ _ _ _ _ _ => rfl) F

theorem decode_value {r : Routine} {C : Code} (h:parseMarked .decision r.code=some C) (F : Word) :
    decisionValue (PCMFullClockWrapper.routine (decode C (parsed_legal h)) r.degreeWord.length) (mark F)=
      decisionValue r (mark F) := by
  have hc:=code_exact C (parsed_legal h)
  have hp:=serialize_exact .decision (code (decode C (parsed_legal h))) (code_legal _)
  rw [hc] at hp
  simp [decisionValue,actualLast,PCMFullClockWrapper.routine,hp,h,unmark_mark,Routine.degree,hc,Bind.bind,Option.bind]

/-- An actual exact-clock stopped wrapper exists for every arbitrary routine. -/
theorem routine_wrapper (r : Routine) :
    ∃ (P : PCMDecisionFull.Spec) (e : Nat),
      ∀ F, decisionValue (PCMFullClockWrapper.routine (PCMFullClockWrapper.spec P (e+1)) (2*(e+1)+12)) (mark F)=
        decisionValue r (mark F) := by
  cases he:parseMarked .decision r.code with
  | none =>
    refine ⟨noSpec,0,?_⟩
    intro F
    rw [PCMFullClockWrapper.clock_preserving,no_value]
    simp [decisionValue,actualLast,he]
  | some C =>
    refine ⟨decode C (parsed_legal he),r.degreeWord.length,?_⟩
    intro F
    rw [PCMFullClockWrapper.clock_preserving]
    exact decode_value he F

#print axioms raw_legal
#print axioms row_exact
#print axioms code_exact
#print axioms parsed_legal
#print axioms no_value
#print axioms decode_value
#print axioms routine_wrapper
end ATG.PaperII.PCMFullDecode
