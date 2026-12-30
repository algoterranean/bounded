import PrefixRuntime
set_option maxRecDepth 10000
namespace ATG.PaperII.BatchPrefixRuntime
open PaperI.Native Loader
open FixedInput (state Q live_state state_dest_bound state_decode state_live_iff work_offset scans_linear)
def sourceRow (C : Code) (x : Bits) (s p a off : Nat) : Row :=
  C.rows.getD (s*972+vsym x p a*243+off) (defaultRow C.q)

def actions (x : Bits) (p a : Nat) (r : Row) : List Nat :=
  [r.actions.getD 0 0,r.actions.getD 1 0,r.actions.getD 2 0,r.actions.getD 3 0,
   r.actions.getD 4 0,nextMove x p a (r.actions.getD 5 1),r.actions.getD 6 1,
   r.actions.getD 7 1,r.actions.getD 8 1,r.actions.getD 9 1,r.actions.getD 10 1]

def translate (C : Code) (x : Bits) (p a : Nat) (r : Row) : Row :=
  ⟨state C x r.dest (nextMode x p a (r.actions.getD 5 1)),actions x p a r⟩

def row (C : Code) (x : Bits) (s a off : Nat) : Row :=
  translate C x (s%W x) a (sourceRow C x (s/W x) (s%W x) a off)

def code (C : Code) (x : Bits) : Code :=
  ⟨Q C x,(List.range (Q C x*972)).map (fun j=>row C x (j/972) (j%972/243) (j%243))⟩

theorem W_eq (x : Bits) : W x=FixedInput.W x := by rfl

theorem vsym_bound (x : Bits) (p a : Nat) (ha:a<4) : vsym x p a<4 := by
  unfold vsym
  split
  · exact inputSymbol_bound _ _
  · split <;> omega

theorem nextMode_bound (x : Bits) (p a mv : Nat) : nextMode x p a mv<FixedInput.W x := by
  unfold nextMode
  split
  · have := Nat.min_le_right (moveHead p mv) (K x); unfold K FixedInput.W at *;omega
  · split <;> unfold K FixedInput.W <;> omega

theorem nextMove_bound (x : Bits) (p a mv : Nat) (hm:mv<3) : nextMove x p a mv<3 := by
  unfold nextMove
  split
  · decide
  · split <;> omega

theorem source_mem (C : Code) (x : Bits) (s p a off : Nat)
    (hc:Legal .decision C) (hs:s<C.q) (ha:a<4) (ho:off<243) : sourceRow C x s p a off∈C.rows := by
  have hv:=vsym_bound x p a ha
  have hl:=hc.2.1
  rw [decision_scans] at hl
  unfold sourceRow
  exact getD_mem (by omega : s*972+vsym x p a*243+off<C.rows.length)

theorem translate_legal (C : Code) (x : Bits) (p a : Nat) (r : Row)
    (hr:rowOK .decision C.q r=true) : rowOK .decision (Q C x) (translate C x p a r)=true := by
  obtain ⟨hd,hl,ha⟩ := (rowOK_iff _ _ _).mp hr
  refine (rowOK_iff _ _ _).mpr ⟨state_dest_bound C x _ _ (nextMode_bound _ _ _ _),rfl,?_⟩
  intro a' hm
  simp only [translate,actions,List.mem_cons,List.not_mem_nil,or_false] at hm
  have h0 (j : Nat) : r.actions.getD j 0<3 := valid_getD ha j 0 (by decide)
  have h1 (j : Nat) : r.actions.getD j 1<3 := valid_getD ha j 1 (by decide)
  rcases hm with h|h|h|h|h|h|h|h|h|h|h <;> subst a' <;> first | exact h0 _ | exact h1 _ | exact nextMove_bound _ _ _ _ (h1 _)

theorem row_legal (C : Code) (x : Bits) (s a off : Nat)
    (hc:Legal .decision C) (hs:s<Q C x) (ha:a<4) (ho:off<243) :
    rowOK .decision (Q C x) (row C x s a off)=true := by
  apply translate_legal
  apply hc.2.2
  apply source_mem C x _ _ a off hc _ ha ho
  rw [W_eq]
  exact (Nat.div_lt_iff_lt_mul (FixedInput.W_pos x)).mpr hs

theorem code_legal (C : Code) (x : Bits) (hc:Legal .decision C) :
    Legal .decision (code C x) := by
  refine ⟨Nat.mul_pos hc.1 (FixedInput.W_pos x),by simp [code,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  apply row_legal _ _ _ _ _ hc
  · exact (Nat.div_lt_iff_lt_mul (by decide : 0<972)).mpr (List.mem_range.mp hj)
  · have := Nat.mod_lt j (by decide : 0<972); omega
  · exact Nat.mod_lt _ (by decide)

def embed (C : Code) (x : Bits) (c : Config) : Config :=
  {c with state:=state C x c.state (mode x c.inputHead),inputHead:=phys x c.inputHead}

theorem actual_translate (C : Code) (x F : Bits) (c : Config)
    (hs:c.state<C.q) (hw:∀ a∈scannedWork .decision c,a<3) :
    actualRule .decision (code C x) F (embed C x c)=
      translate C x (mode x c.inputHead) (inputSymbol F (phys x c.inputHead))
        (actualRule .decision C (full x F) c) := by
  have hp : mode x c.inputHead<FixedInput.W x := mode_bound x c.inputHead
  have hl:=live_state C x c.state (mode x c.inputHead) hs hp
  have hd:=state_decode C x c.state (mode x c.inputHead) hs hp
  have hoff:=work_offset c hw
  have hwork:scannedWork .decision (embed C x c)=scannedWork .decision c := rfl
  let a := inputSymbol F (phys x c.inputHead)
  let off := scanCode 0 (scannedWork .decision c)
  have ha:a<4:=inputSymbol_bound _ _
  have hlen:(scannedWork .decision c).length=5:=by simp [scannedWork,tapes]
  have hidx : rowIndex .decision (embed C x c).state
      (inputSymbol F (embed C x c).inputHead) (scannedWork .decision (embed C x c)) =
      state C x c.state (mode x c.inputHead)*972+a*243+off := by
    rw [hwork]
    unfold rowIndex
    rw [scans_linear]
    simp [a,off,embed,hlen,decision_scans,Nat.add_assoc]
  let j:=state C x c.state (mode x c.inputHead)*972+a*243+off
  have hj:j<Q C x*972 := by dsimp [j]; omega
  have hq:j/972=state C x c.state (mode x c.inputHead) := by dsimp [j]; omega
  have ha' : j%972/243=a := by dsimp [j]; omega
  have ho:j%243=off := by dsimp [j]; omega
  unfold actualRule code
  rw [hidx]
  change ((List.range (Q C x*972)).map (fun j=>row C x (j/972) (j%972/243) (j%243))).getD j _=_
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hj,Option.map_some,Option.getD_some,hq,ha',ho]
  rw [row,W_eq,hd.1,hd.2]
  apply congrArg (translate C x (mode x c.inputHead) a)
  unfold sourceRow rowIndex
  rw [scans_linear]
  simp [hlen,decision_scans,a,off,vsym_exact,Nat.add_assoc]

theorem apply_translate (C : Code) (x F : Bits) (c : Config) (r : Row)
    (hh:c.inputHead≤(full x F).length+1) (hr:rowOK .decision C.q r=true) :
    applyRow .decision F (embed C x c)
      (translate C x (mode x c.inputHead) (inputSymbol F (phys x c.inputHead)) r)=
      embed C x (applyRow .decision (full x F) c r) := by
  have ha := (rowOK_iff _ _ _).mp hr
  have hm : r.actions.getD 5 1<3 := valid_getD ha.2.2 5 1 (by decide)
  obtain ⟨hmode,hphys⟩:=shift_exact x F c.inputHead (r.actions.getD 5 1) hh hm
  cases c
  simp at hmode hphys
  simp [applyRow,embed,translate,actions,tapes,List.range_succ,appendAction,hmode,hphys]

theorem step_sim (C : Code) (x F : Bits) (c : Config)
    (hc:Legal .decision C) (hh:c.inputHead≤(full x F).length+1)
    (hw:∀ a∈scannedWork .decision c,a<3) :
    step .decision (some (code C x)) F (embed C x c)=embed C x (step .decision (some C) (full x F) c) := by
  have hp:mode x c.inputHead<FixedInput.W x:=mode_bound x c.inputHead
  by_cases hs:c.state<C.q
  · have hL: (embed C x c).state<(code C x).q := live_state C x _ _ hs hp
    have hr : rowOK .decision C.q (actualRule .decision C (full x F) c)=true := by
      apply hc.2.2
      unfold actualRule
      apply getD_mem
      have hb:=rowIndex_bound .decision C.q c.state (inputSymbol (full x F) c.inputHead)
        (scannedWork .decision c) hs (inputSymbol_bound _ _) (by simp [scannedWork]) hw
      rwa [←hc.2.1] at hb
    simp only [step,hs,hL,if_pos,actual_translate C x F c hs hw,apply_translate C x F c _ hh hr]
  · have hL: ¬(embed C x c).state<(code C x).q := by
      change ¬state C x c.state (mode x c.inputHead)<Q C x
      rw [state_live_iff C x _ _ hp]
      exact hs
    simp only [step,hs,hL,if_false]

#print axioms code_legal
#print axioms actual_translate
#print axioms apply_translate
#print axioms step_sim
end ATG.PaperII.BatchPrefixRuntime
