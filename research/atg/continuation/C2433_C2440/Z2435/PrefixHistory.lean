import PrefixCode
namespace ATG.PaperII.BatchPrefixRuntime
open PaperI.Native Loader
open FixedInput (state Q live_state state_live_iff)

theorem embed_initial (C : Code) (x : Bits) (T : Nat) (hc:Legal .decision C) :
    embed C x (initial .decision (some C) T)=initial .decision (some (code C x)) T := by
  have hn:C.rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro h
    have hl:=hc.2.1
    rw [h] at hl
    simp [decision_scans] at hl
    have := hc.1
    omega
  have hc' := code_legal C x hc
  have hn':(code C x).rows.isEmpty=false := by
    apply List.isEmpty_eq_false_iff.mpr
    intro h
    have hl:=hc'.2.1
    rw [h] at hl
    simp [decision_scans] at hl
    have := hc'.1
    omega
  simp [initial,hn,hn',embed,state,hc.1,mode,phys]

theorem chain_sim (C : Code) (x F : Bits) (T i t : Nat) (c : Config)
    (hc:Legal .decision C) (hi:PaperI.Native.Inv .decision (some C) (full x F) T i c) :
    makeChain (step .decision (some (code C x)) F) (embed C x c) t=
      (makeChain (step .decision (some C) (full x F)) c t).map (embed C x) := by
  induction t generalizing i c with
  | zero => rfl
  | succ t ih =>
    rw [makeChain,step_sim C x F c hc hi.2.1 (inv_scanned hi),makeChain,List.map_cons,
      ih (i+1) _ (inv_step (serialize_exact _ _ hc) hi)]

theorem terminal_yes (C : Code) (x : Bits) (c : Config) (h:c.state=C.q) :
    (embed C x c).state=(code C x).q := by simp [embed,state,h,code]

theorem terminal_no (C : Code) (x : Bits) (c : Config) (h:c.state=C.q+1) :
    (embed C x c).state=(code C x).q+1 := by simp [embed,state,h,code]; omega

theorem embed_live (C : Code) (x : Bits) (c : Config) :
    (embed C x c).state<(code C x).q ↔ c.state<C.q :=
  state_live_iff C x _ _ (mode_bound _ _)

theorem getD_map (C : Code) (x : Bits) (c : Config) (l : List Config) (j : Nat)
    (hj:j<l.length) : (l.map (embed C x)).getD j (embed C x c)=embed C x (l.getD j c) := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]

/-- Exact first-terminal record with no source query-independent
generator assumption. Runtime on the specialized machine is identical
to runtime of source execution on seed ++ delimiter ++ query. -/
theorem first_terminal_sim (C : Code) (x F : Bits) (T : Nat) (Z : List Config)
    (hc : Legal .decision C) (hz : firstTerminalRows .decision C (full x F) T Z) :
    firstTerminalRows .decision (code C x) F T (Z.map (embed C x)) := by
  let c := initial .decision (some C) T
  let f := step .decision (some C) (full x F)
  have he:Z=makeChain f c T := by
    apply chain_unique f hz.1.2.2 (makeChain_valid _ _ _)
    · rw [hz.1.2.1,makeChain_head]
    · rw [hz.1.1,makeChain_length]
  have ht := chain_sim C x F T 0 T c hc (initial_inv _ _ _ _)
  rw [embed_initial C x T hc,←he] at ht
  refine ⟨?_,hz.2.1,?_,?_⟩
  · rw [←ht]
    exact ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩
  · intro j hj
    rw [←embed_initial C x T hc,getD_map]
    · exact (embed_live C x _).mpr (hz.2.2.1 j hj)
    · rw [hz.1.1];omega
  · rw [←embed_initial C x T hc,getD_map]
    · rcases hz.2.2.2 with hs|hs
      · exact Or.inl (terminal_yes C x _ hs)
      · exact Or.inr (terminal_no C x _ hs)
    · rw [hz.1.1];omega

theorem code_size (C : Code) (x : Bits) (hc:Legal .decision C) :
    let B:=C.q*(x.length+2)
    (markedCode .decision (code C x)).length ≤ B+2+B*972*(B+24) := by
  intro B
  rw [serialize_length _ _ (code_legal _ _ hc)]
  change B+2+B*972*(width B+22)≤_
  have hw:width B≤B+2:=by unfold width; have:=Nat.log2_le_self (B+1);omega
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (by omega)) _

#print axioms embed_initial
#print axioms chain_sim
#print axioms first_terminal_sim
#print axioms code_size
end ATG.PaperII.BatchPrefixRuntime
