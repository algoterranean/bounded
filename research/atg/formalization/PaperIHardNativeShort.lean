import PaperIHardNativeBehavior

/-! Actual finite short certificates are hardwired without an algorithm for
SAT. Each accepted output is a genuine ordinary raw (unshifted) satisfying
assignment, not the auxiliary shifted compiler wire. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula
open ATG.PaperII.RawParser
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
noncomputable section

theorem beValue_snoc (F : Bits) (x : Bool) :
    beValue (F++[x])=2*beValue F+bitNat x := by
  induction F with
  | nil=>simp [beValue]
  | cons a F ih=>
    simp only [List.cons_append,beValue,List.length_append,List.length_cons,List.length_nil,
      Nat.zero_add,pow_succ,ih]
    ring

theorem trieNode_take (F : Bits) (t : Nat) (ht : t≤F.length) :
    trieNode F t=2^t+beValue (F.take t) := by
  induction t with
  | zero=>rfl
  | succ t ih=>
    have hh : t<F.length := by omega
    simp only [trieNode,ih hh.le,pow_succ]
    rw [List.take_succ_eq_append_getElem hh,beValue_snoc]
    rw [show F.getD t false=F[t] from by simp [List.getD_eq_getElem?_getD,hh]]
    omega

theorem trieNode_full (F : Bits) : trieNode F F.length=2^F.length+beValue F := by
  rw [trieNode_take F F.length le_rfl,List.take_length]

theorem trieNode_injective (F G : Bits) (he : trieNode F F.length=trieNode G G.length) :
    F=G := by
  have hf:=trieNode_bounds F F.length
  have hg:=trieNode_bounds G G.length
  have hlen : F.length=G.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with h|h
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show F.length+1≤G.length by omega)
      omega
    · have hp := Nat.pow_le_pow_right (by decide : 0<2) (show G.length+1≤F.length by omega)
      omega
  have hval : beValue F=beValue G := by
    rw [trieNode_full,trieNode_full,hlen] at he
    omega
  exact beValue_injective hlen hval

def answerWitness (h node : Nat) : Prop :=
  ∃ F w : Bits,F.length≤h∧trieNode F F.length=node∧verify (mark F) (mark w)=true

def hardwiredAnswer (h node : Nat) : Option Bits := by
  classical
  exact if hw : answerWitness h node then some (Classical.choose (Classical.choose_spec hw)) else none

theorem hardwired_correct {h node : Nat} {w : Bits} (hw : hardwiredAnswer h node=some w) :
    ∃ F : Bits,F.length≤h∧trieNode F F.length=node∧verify (mark F) (mark w)=true := by
  classical
  unfold hardwiredAnswer at hw
  split at hw
  next hs=>
    have he:=Option.some.inj hw
    exact ⟨Classical.choose hs,by rw [←he];exact Classical.choose_spec (Classical.choose_spec hs)⟩
  next=>contradiction

theorem hardwired_len (h node : Nat) (w : Bits) (hw : hardwiredAnswer h node=some w) : w.length≤h := by
  obtain ⟨F,hF,_,hv⟩:=hardwired_correct hw
  have hh:=verifying_assignment_bound (mark F) (mark w) hv
  simp [mark] at hh
  omega

theorem hardwired_short_success (h : Nat) (F a : Bits) (hn : F.length≤h)
    (ha : verify (mark F) (mark a)=true) :
    ∃ w,hardwiredAnswer h (trieNode F F.length)=some w ∧
      verify (mark F) (mark w)=true ∧ w.length≤F.length := by
  have hx : answerWitness h (trieNode F F.length) := ⟨F,a,hn,rfl,ha⟩
  let w:=Classical.choose (Classical.choose_spec hx)
  have hw : hardwiredAnswer h (trieNode F F.length)=some w := by
    unfold hardwiredAnswer;rw [dif_pos hx]
  obtain ⟨G,_,hg,hv⟩:=hardwired_correct hw
  have he:=trieNode_injective G F hg
  subst G
  have hb:=verifying_assignment_bound (mark F) (mark w) hv
  simp [mark] at hb
  exact ⟨w,hw,hv,hb⟩

theorem emit_next_plan (L : Layout) (node j : Nat) (w : Bits)
    (H : Fits L) (hn : node<trieEnd L) (hw : L.answer node=some w) (hj : j<w.length)
    (i : Nat) :
    plan L (emitState L node j) i=
      ⟨emitState L node (j+1),1,if w.getD j false then 2 else 1⟩ := by
  have hj' : j<L.h+1 := by have := H.answer_len node w hw;omega
  have hbase : trieEnd L≤emitState L node j := by unfold emitState emitBase;omega
  have hp : emitState L node j≠0 := by have:=trieEnd_pos L;omega
  have hpath := (emit_live L H node j hn (by omega)).1
  obtain ⟨hd,hm⟩:=emit_decode L node j hj'
  simp only [plan,hp,if_false,not_lt.mpr hbase,hpath,if_true,hd,hm,hw,hj]

theorem emit_last_plan (L : Layout) (node : Nat) (w : Bits)
    (H : Fits L) (hn : node<trieEnd L) (hw : L.answer node=some w) (i : Nat) :
    plan L (emitState L node w.length) i=⟨L.q,1,0⟩ := by
  have hj : w.length≤L.h := H.answer_len node w hw
  have hbase : trieEnd L≤emitState L node w.length := by unfold emitState emitBase;omega
  have hp : emitState L node w.length≠0 := by have:=trieEnd_pos L;omega
  have hpath := (emit_live L H node w.length hn hj).1
  obtain ⟨hd,hm⟩:=emit_decode L node w.length (by omega)
  simp only [plan,hp,if_false,not_lt.mpr hbase,hpath,if_true,hd,hm,hw,lt_irrefl]

theorem short_enter_plan (L : Layout) (F w : Bits) (hn : F.length≤L.h)
    (hw : L.answer (trieNode F F.length)=some w) :
    plan L (trieNode F F.length) (inputSymbol F (F.length+1))=
      ⟨emitState L (trieNode F F.length) 0,1,0⟩ := by
  obtain ⟨hl,hu⟩:=trieNode_bounds F F.length
  have hp : trieNode F F.length≠0 := by have:=Nat.pow_pos (by decide : 0<2) (n:=F.length);omega
  have hu' : trieNode F F.length<trieEnd L := hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have hi : inputSymbol F (F.length+1)=3 := by simp [inputSymbol,show ¬F.length+1≤F.length by omega]
  simp only [hi,plan,hp,if_false,hu',if_true,hw]

theorem runAt_short_enter (L : Layout) (H : Fits L) (F w : Bits) (T : Nat)
    (hn : F.length≤L.h) (hw : L.answer (trieNode F F.length)=some w) :
    runAt L F T (F.length+2)=cfg T (emitState L (trieNode F F.length) 0) (F.length+1) [] := by
  rw [show F.length+2=(F.length+1)+1 by omega,runAt,runAt_trie L H F T F.length hn le_rfl]
  have hu' : trieNode F F.length<trieEnd L := (trieNode_bounds F F.length).2.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
  have he := (emit_live L H _ 0 hu' (Nat.zero_le _)).2
  rw [cfg_step L F T _ _ [] (trie_live L H _ hu') _ (short_enter_plan L F w hn hw)
    (by change emitState L (trieNode F F.length) 0≤L.q+1;omega) (by simp) (by simp),
    move_still _ _ (by omega)]
  rfl

theorem append_bit (x : Bool) : appendAction .search (if x then 2 else 1)=[x] := by cases x <;> rfl

theorem runAt_short_emit (L : Layout) (H : Fits L) (F w : Bits) (T j : Nat)
    (hn : F.length≤L.h) (hw : L.answer (trieNode F F.length)=some w) (hj : j≤w.length) :
    runAt L F T (F.length+2+j)=
      cfg T (emitState L (trieNode F F.length) j) (F.length+1) (w.take j) := by
  induction j with
  | zero=>exact runAt_short_enter L H F w T hn hw
  | succ j ih=>
    have hj' : j<w.length := by omega
    have hW := H.answer_len _ _ hw
    have hu' : trieNode F F.length<trieEnd L := (trieNode_bounds F F.length).2.trans_le
      (Nat.pow_le_pow_right (by decide) (by omega))
    have hs := (emit_live L H _ j hu' (by omega)).2
    have hd := (emit_live L H _ (j+1) hu' (by omega)).2
    rw [show F.length+2+(j+1)=F.length+2+j+1 by omega,runAt,ih hj'.le]
    rw [cfg_step L F T _ _ _ hs _ (emit_next_plan L _ j w H hu' hw hj' _)
      (by change emitState L (trieNode F F.length) (j+1)≤L.q+1;omega) (by simp)
      (by change (if w.getD j false then 2 else 1)≤2;split <;> omega),
      move_still _ _ (by omega),append_bit]
    rw [List.take_succ_eq_append_getElem hj']
    simp [List.getD_eq_getElem?_getD,hj']

theorem runAt_short_accept (L : Layout) (H : Fits L) (F w : Bits) (T : Nat)
    (hn : F.length≤L.h) (hw : L.answer (trieNode F F.length)=some w) :
    runAt L F T (F.length+3+w.length)=cfg T L.q (F.length+1) w := by
  rw [show F.length+3+w.length=F.length+2+w.length+1 by omega,runAt,
    runAt_short_emit L H F w T w.length hn hw le_rfl]
  have hu' : trieNode F F.length<trieEnd L := (trieNode_bounds F F.length).2.trans_le
    (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := (emit_live L H _ w.length hu' (H.answer_len _ _ hw)).2
  rw [cfg_step L F T _ _ _ hs _ (emit_last_plan L _ w H hu' hw _)
    (by change L.q≤L.q+1;omega) (by simp) (by simp),move_still _ _ (by omega)]
  simp [appendAction]

/-- Every genuinely positive short word succeeds within every standard
fixed clock exponent j≥2, with the actual ordinary unshifted verifier. -/
theorem actual_short_success_all_clocks (L : Layout) (H : Fits L)
    (hAns : L.answer=hardwiredAnswer L.h) (F a : Bits) (T j : Nat)
    (hn : F.length≤L.h) (ha : verify (mark F) (mark a)=true)
    (hj : 2≤j) :
    let c:=runAt L F T ((F.length+2)^j)
    c.state=L.q ∧ verify (mark F) (mark c.output)=true := by
  obtain ⟨w,hw,hv,hl⟩:=hardwired_short_success L.h F a hn ha
  have he : L.answer (trieNode F F.length)=some w := by rw [hAns];exact hw
  have hac := runAt_short_accept L H F w T hn he
  have ht : F.length+3+w.length≤(F.length+2)^j := by
    have h2 : F.length+3+w.length≤(F.length+2)^2 := by nlinarith
    exact h2.trans (Nat.pow_le_pow_right (by omega : 0<F.length+2) hj)
  have hs : L.q≤(runAt L F T (F.length+3+w.length)).state := by rw [hac];exact le_rfl
  dsimp only
  rw [runAt_freeze L F T _ _ ht hs,hac]
  exact ⟨rfl,hv⟩

#print axioms beValue_snoc
#print axioms trieNode_take
#print axioms trieNode_full
#print axioms trieNode_injective
#print axioms hardwired_correct
#print axioms hardwired_len
#print axioms hardwired_short_success
#print axioms emit_next_plan
#print axioms emit_last_plan
#print axioms short_enter_plan
#print axioms runAt_short_enter
#print axioms append_bit
#print axioms runAt_short_emit
#print axioms runAt_short_accept
#print axioms actual_short_success_all_clocks
end
end PaperI.HardNative
