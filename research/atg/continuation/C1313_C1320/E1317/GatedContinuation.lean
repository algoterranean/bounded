import StatusStrip
import PaperIIFiniteList
/-! Actual status-aware native dispatch composition. Generic legal
continuation D (in particular the existing DynamicVerifier code)
is entered only on a genuine true status tag, with the raw candidate
and exact normalized origin. False status exits without executing D. -/
set_option maxHeartbeats 800000
set_option maxRecDepth 10000
set_option linter.unusedVariables false
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.GatedContinuation1317
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.StatusStrip1308
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain firstTerminal firstTerminal_exact)
open ATG.PaperII.FiniteList (Runs endAt tr branch_legal_wide inv_replace_state run_inv run_exit run_branch_then run_branch_prefix getD_map_tr)
open ATG.PaperII.Comparator (branchCode branchCfg branchDest)

def gated (D:Code):Code:=branchCode gate D 0 (D.q+1)

theorem gated_legal (D:Code) (hD:Legal .decision D):Legal .decision (gated D):=
  branch_legal_wide _ _ _ _ gate_legal hD (Nat.zero_le _) (Nat.le_refl _)

theorem gated_parse (D:Code) (hD:Legal .decision D):
    parseMarked .decision (markedCode .decision (gated D))=some (gated D):=
  serialize_exact _ _ (gated_legal D hD)

theorem gated_q (D:Code):(gated D).q=5+D.q:=rfl

/-- The concrete physical E1308 layout equals the previously pinned
native preloaded verifier layout, up to the state label. -/
theorem cfg_key (a:Bits) (T s:Nat) (ha:a.length≤T):
    cfg T s 0 (sym a) blank=shiftConfig s (KeyMove.initialCfg a [] T):=by
  rw [normalized_literal a T s ha]
  simp [shiftConfig,KeyMove.initialCfg,KeyMove.cfg,KeyMove.symbol_tab T a ha,
    KeyMove.symbol_tab T [] (Nat.zero_le _),KeyMove.blank_tab,Comparator.tape]

theorem cfg_key_zero (a:Bits) (T:Nat) (ha:a.length≤T):
    cfg T 0 0 (sym a) blank=KeyMove.initialCfg a [] T:=by
  rw [cfg_key _ _ _ ha]
  rfl

theorem gate_inv (F a:Bits) (T:Nat) (ha:a.length≤T):
    Inv .decision (some gate) F T 0 (cfg T 0 0 (sym a) blank):=by
  rw [cfg_key_zero a T ha]
  have h:=KeyMove.initial_inv a [] F T
  exact inv_replace_state _ _ _ _ _ 0 _ h (Nat.zero_le _)

theorem gate_runs (F a:Bits) (b:Bool) (T:Nat) (ha:a.length+1≤T):
    Runs gate F (cfg T 0 0 (sym (a++[b])) blank) (sliceTime a)
      (cfg T (terminal b) 0 (sym a) blank):=by
  let c:=cfg T 0 0 (sym (a++[b])) blank
  refine ⟨?_,?_⟩
  · change (makeChain (step .decision (some gate) F) c (sliceTime a)).getD (sliceTime a) c=_
    rw [←iterate_chain]
    exact exact_run _ _ _ _ ha
  · intro j hj
    change ((makeChain (step .decision (some gate) F) c (sliceTime a)).getD j c).state<gate.q
    rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain]
    exact exact_live F a b T j ha hj

/-- Actual rejecting original tag: direct final NO exit in the combined
machine, with raw candidate and true-origin tape layout, independently
of anything the continuation might otherwise have computed. -/
theorem reject_runs (D:Code) (F a:Bits) (T:Nat) (hD:Legal .decision D)
    (ha:a.length+1≤T):
    Runs (gated D) F (cfg T 0 0 (sym (a++[false])) blank) (sliceTime a)
      (shiftConfig ((gated D).q+1) (KeyMove.initialCfg a [] T)):=by
  have hw:(a++[false]).length≤T:=by simp;omega
  have hrun:=gate_runs F a false T ha
  have hexit:=run_exit gate D F _ _ T 0 (sliceTime a) 0 (D.q+1)
    gate_legal (gate_inv F (a++[false]) T hw) (by simp [sliceTime]) hrun
  have he:branchCfg gate.q (gate.q+0) (gate.q+(D.q+1))
    (cfg T (terminal false) 0 (sym a) blank)=
      shiftConfig ((gated D).q+1) (KeyMove.initialCfg a [] T):=by
    rw [cfg_key a T _ (by omega)]
    change branchCfg 5 (5+0) (5+(D.q+1))
      (shiftConfig 6 (KeyMove.initialCfg a [] T))=_
    rw [gated_q]
    simp [branchCfg,branchDest,shiftConfig,KeyMove.initialCfg,KeyMove.cfg,Nat.add_assoc]
  rw [he] at hexit
  exact hexit

/-- True tag: exact actual native branch relocation enters continuation
D at real state zero, with the untagged raw candidate in original
preloaded verifier layout. The full trajectory then matches D's
actual live-predecessor run, shifted by five states. -/
theorem accept_runs (D:Code) (F a:Bits) (T u:Nat) (z:Config)
    (hD:Legal .decision D) (ha:a.length+1≤T)
    (hRun:Runs D F (KeyMove.initialCfg a [] T) u z):
    Runs (gated D) F (cfg T 0 0 (sym (a++[true])) blank) (sliceTime a+u)
      (shiftConfig gate.q z):=by
  let c:=cfg T 0 0 (sym (a++[true])) blank
  let mid:=cfg T (terminal true) 0 (sym a) blank
  have hw:(a++[true]).length≤T:=by simp;omega
  have hgate:=gate_runs F a true T ha
  have hi:=gate_inv F (a++[true]) T hw
  have hmid:{mid with state:=0}=KeyMove.initialCfg a [] T:=cfg_key_zero a T (by omega)
  have hInv:=run_inv _ _ _ _ T 0 (sliceTime a) gate_legal hi hgate
  have hInvD:=inv_replace_state gate D F T (0+sliceTime a) 0 mid hInv (Nat.zero_le _)
  have hRun':Runs D F {mid with state:=0} u z:=by rw [hmid];exact hRun
  have hc:mid.state=gate.q:=rfl
  exact run_branch_then gate D F c mid z T 0 (sliceTime a) u 0 (D.q+1) 0
    gate_legal hD hi (by simp [sliceTime]) hgate (Or.inl ⟨hc,rfl⟩) hRun' hInvD

theorem runs_first (C:Code) (F:Bits) (c z:Config) (t B:Nat)
    (ht:t≤B) (he:C.q≤z.state) (h:Runs C F c t z):
    firstTerminal (step .decision (some C) F) C.q c B=some t:=by
  apply (firstTerminal_exact _ _ _ _ _).mpr
  refine ⟨ht,?_,?_⟩
  · rw [iterate_chain]
    change C.q≤(endAt C F c t).state
    rw [h.1]
    exact he
  · intro i hi
    rw [iterate_chain,←makeChain_getD_at _ _ c t i (by omega)]
    exact h.2 i hi

/-- First-terminal guarantee on false tag, without a termination
hypothesis at all for the skipped continuation. -/
theorem reject_first (D:Code) (F a:Bits) (T B:Nat) (hD:Legal .decision D)
    (ha:a.length+1≤T) (hB:sliceTime a≤B):
    firstTerminal (step .decision (some (gated D)) F) (gated D).q
      (cfg T 0 0 (sym (a++[false])) blank) B=some (sliceTime a):=by
  have h:=reject_runs D F a T hD ha
  apply runs_first _ _ _ _ _ _ hB _ h
  change (gated D).q≤(gated D).q+1+0
  omega

/-- If D truly reaches a native terminal at u, the accepted path's
first terminal is exactly strip ticks plus D ticks, with the actual
D accepting/rejecting state transported by the fixed offset. -/
theorem accept_first (D:Code) (F a:Bits) (T u B:Nat) (z:Config)
    (hD:Legal .decision D) (ha:a.length+1≤T)
    (hRun:Runs D F (KeyMove.initialCfg a [] T) u z)
    (hstop:D.q≤z.state) (hB:sliceTime a+u≤B):
    firstTerminal (step .decision (some (gated D)) F) (gated D).q
      (cfg T 0 0 (sym (a++[true])) blank) B=some (sliceTime a+u):=by
  apply runs_first _ _ _ _ _ _ hB _ (accept_runs _ _ _ _ _ _ hD ha hRun)
  change 5+D.q≤5+z.state
  omega

theorem accept_label (D:Code) (z:Config) (b:Bool)
    (hz:z.state=if b then D.q else D.q+1):
    (shiftConfig gate.q z).state=
      (if b then (gated D).q else (gated D).q+1):=by
  cases b <;> simp [shiftConfig,gated_q,show gate.q=5 from rfl,hz,Nat.add_assoc]


/-- Every actual pre-exit state on a false tag remains in the gate's
state block [0,4]. In particular the appended continuation cannot be
executed speculatively or even for one step. -/
theorem reject_no_D (D:Code) (F a:Bits) (T j:Nat)
    (ha:a.length+1≤T) (hj:j<sliceTime a):
    (iterate (step .decision (some (gated D)) F)
      (cfg T 0 0 (sym (a++[false])) blank) j).state<gate.q:=by
  let c:=cfg T 0 0 (sym (a++[false])) blank
  have hw:(a++[false]).length≤T:=by simp;omega
  have hrun:=gate_runs F a false T ha
  have hInv:=gate_inv F (a++[false]) T hw
  have hp:=run_branch_prefix gate D F c _ T 0 (sliceTime a) 0 (D.q+1)
    gate_legal hInv (by simp [sliceTime]) hrun
  change (iterate (step .decision (some (gated D)) F) c j).state<gate.q
  rw [iterate_chain,←makeChain_getD_at _ _ c (sliceTime a) j (by omega)]
  change ((tr (branchCode gate D 0 (D.q+1)) F c (sliceTime a)).getD j c).state<gate.q
  rw [hp,getD_map_tr _ _ _ _ _ _ _ (by omega),
    Comparator.branch_live_id _ _ _ _ (hrun.2 j hj)]
  exact hrun.2 j hj

/-! Concrete independent actual verifier example. Move the real
candidate from one work tape to zero, then use the pinned actual
native comparator on external F. This is NOT a SAT verifier, but
shows the arbitrary-continuation interface executes a substantial
existing real computation, not just a dummy fixed return. -/
def eqVerifier:Code:=branchCode KeyMove.moveCode Comparator.code 0 (Comparator.code.q+1)
def eqTime (a F:Bits):Nat:=KeyMove.move_time a []+Comparator.elapsed a F

theorem eqVerifier_legal:Legal .decision eqVerifier:=
  branch_legal_wide _ _ _ _ KeyMove.moveCode_legal Comparator.code_legal
    (Nat.zero_le _) (Nat.le_refl _)

theorem eqVerifier_q:eqVerifier.q=5:=rfl

theorem eqVerifier_runs (a F:Bits) (T:Nat) (ha:a.length≤T):
    Runs eqVerifier F (KeyMove.initialCfg a [] T) (eqTime a F)
      (shiftConfig KeyMove.moveCode.q
        (Comparator.cfg a T (if a=F then 2 else 3) (Comparator.common a F)
          (Comparator.common a F+1))) :=by
  let c:=KeyMove.initialCfg a [] T
  let mid:=Comparator.cfg a T 3 0 0
  let z:=Comparator.cfg a T (if a=F then 2 else 3) (Comparator.common a F)
          (Comparator.common a F+1)
  have hK:KeyMove.K a []≤T:=by simpa [KeyMove.K] using ha
  have hm:Runs KeyMove.moveCode F c (KeyMove.move_time a []) mid:=
    ⟨KeyMove.move_places_key a [] F T hK,fun j hj=>KeyMove.move_live a [] F T j hK hj⟩
  have hb:Runs Comparator.code F {mid with state:=0} (Comparator.elapsed a F) z:=
    ⟨Comparator.cmpTrace_last a F T ha,fun j hj=>Comparator.cmpTrace_live a F T j ha hj⟩
  have hi:=KeyMove.initial_inv a [] F T
  have hmInv:=run_inv _ _ _ _ T 0 (KeyMove.move_time a []) KeyMove.moveCode_legal hi hm
  have hbInv:=inv_replace_state KeyMove.moveCode Comparator.code F T _
    0 mid hmInv (Nat.zero_le _)
  have htime:0<KeyMove.move_time a []:=by unfold KeyMove.move_time;omega
  exact run_branch_then KeyMove.moveCode Comparator.code F c mid z
    T 0 _ _ 0 (Comparator.code.q+1) 0 KeyMove.moveCode_legal Comparator.code_legal
    hi htime hm (Or.inl ⟨rfl,rfl⟩) hb hbInv

/-- Full actual status-gated equality verifier at its original
terminal, with exact timing and true/false result. -/
theorem gated_eq_first (a F:Bits) (b:Bool) (T B:Nat) (ha:a.length+1≤T)
    (hB:sliceTime a+(if b then eqTime a F else 0)≤B):
    firstTerminal (step .decision (some (gated eqVerifier)) F) (gated eqVerifier).q
      (cfg T 0 0 (sym (a++[b])) blank) B=
      some (sliceTime a+(if b then eqTime a F else 0)) ∧
    (iterate (step .decision (some (gated eqVerifier)) F)
      (cfg T 0 0 (sym (a++[b])) blank)
      (sliceTime a+(if b then eqTime a F else 0))).state=
        (if b=true ∧ a=F then (gated eqVerifier).q else (gated eqVerifier).q+1):=by
  cases b
  · simp only [Bool.false_eq_true,if_false,Nat.add_zero,false_and] at hB ⊢
    refine ⟨reject_first _ _ _ _ _ eqVerifier_legal ha hB,?_⟩
    have h:=reject_runs eqVerifier F a T eqVerifier_legal ha
    rw [iterate_chain]
    change (endAt (gated eqVerifier) F (cfg T 0 0 (sym (a++[false])) blank) (sliceTime a)).state=_
    rw [h.1]
    rfl
  · simp only [if_pos rfl,true_and] at hB ⊢
    let z:=shiftConfig KeyMove.moveCode.q
        (Comparator.cfg a T (if a=F then 2 else 3) (Comparator.common a F)
          (Comparator.common a F+1))
    have hD:=eqVerifier_runs a F T (by omega)
    have hs:eqVerifier.q≤z.state:=by
      change 5≤3+(if a=F then 2 else 3)
      split <;> omega
    refine ⟨accept_first _ _ _ _ _ _ z eqVerifier_legal ha hD hs hB,?_⟩
    have h:=accept_runs eqVerifier F a T _ z eqVerifier_legal ha hD
    rw [iterate_chain]
    change (endAt (gated eqVerifier) F (cfg T 0 0 (sym (a++[true])) blank)
      (sliceTime a+eqTime a F)).state=_
    rw [h.1]
    change 5+(3+(if a=F then 2 else 3))=(if a=F then 10 else 11)
    split <;> rfl


def test (a F:Bits) (b:Bool) (T:Nat):Option Nat×Nat:=
  let B:=sliceTime a+(if b then eqTime a F else 0)
  let G:=step .decision (some (gated eqVerifier)) F
  let c:=cfg T 0 0 (sym (a++[b])) blank
  (firstTerminal G (gated eqVerifier).q c B,(iterate G c B).state)

#eval test [] [] true 12
#eval test [] [] false 12
#eval test [true] [true] true 16
#eval test [true] [false] true 16
#eval test [true] [true] false 16
#eval test [false,true] [false] true 24
#eval test [false,true] [false,true] true 24
#eval test [false,true] [false,true] false 24

example:test [] [] true 12=(some 10,10):=by native_decide
example:test [] [] false 12=(some 5,11):=by native_decide
example:test [true] [true] true 16=(some 15,10):=by native_decide
example:test [true] [false] true 16=(some 14,11):=by native_decide
example:test [true] [true] false 16=(some 7,11):=by native_decide
example:test [false,true] [false] true 24=(some 19,11):=by native_decide
example:test [false,true] [false,true] true 24=(some 20,10):=by native_decide
example:test [false,true] [false,true] false 24=(some 9,11):=by native_decide

#print axioms reject_no_D
#print axioms eqVerifier_runs
#print axioms gated_eq_first

#print axioms gated_legal
#print axioms gated_parse
#print axioms cfg_key
#print axioms gate_runs
#print axioms reject_runs
#print axioms accept_runs
#print axioms reject_first
#print axioms accept_first
#print axioms accept_label
end ATG.PaperII.GatedContinuation1317
