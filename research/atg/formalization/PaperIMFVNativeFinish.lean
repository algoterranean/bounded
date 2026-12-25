import PaperIMFVNativeGate
import PaperIMFVStandardTerminal
import PaperINativeSATSolve

/-! Entire exact polynomial native execution: physical initialization,
reverse leaf load, descending gate queue, and first terminal extraction.
The inclusive native ordinary clock is (raw.length+2)^2. -/
namespace PaperI.MFV.NativeSolver
open PaperI.Native PaperI.NativeSATTape PaperI.NativeFormula
open ATG.PaperII.PCMDecisionTwin ATG.PaperII.Loader ATG.PaperII.FairProducer
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add iter_chain)
open ATG.StandardV0 ATG.CanonicalStrings PaperI.AdviceGrant
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

def queueStart (a v : Nat) : Nat := 1+2*(a-1-v)
def gateCfg (T a : Nat) (F : PaperI.Native.Bits) (v : Nat) : Config :=
  cfg T 5 (a+2+v) (queueStart a v+(gateQueue a F v).length) (a-v+1)
    (queueTape T (queueStart a v) (gateQueue a F v)) (tally T a)

theorem load_all (T a : Nat) (F : PaperI.Native.Bits) (hV:ValidAt a (mark F)) (hT:a≤T) :
    iter (step .decision (some nativeCode) F)
      (initial .decision (some nativeCode) T) (4*a+5)=gateCfg T a F (a-1) := by
  have ha:0<a := hV.1
  have hL:=valid_raw_length F a hV
  have htime:4*a+5=1+(a+(1+(2*a+(1+(a+2))))) := by omega
  rw [htime,iter_add]
  have hs:iter (step .decision (some nativeCode) F) (initial .decision (some nativeCode) T) 1=
      cfg T 1 1 1 1 (queueTape T 1 []) (queueTape T 1 []) := by simpa [iter] using start_mfv T F
  rw [hs,iter_add,header_scan T a a F (by omega) (by omega) hT (fun j hj=>valid_raw_header _ _ _ hV hj)]
  rw [iter_add]
  have hd:iter (step .decision (some nativeCode) F) (cfg T 1 (a+1) 1 (a+1) (queueTape T 1 []) (queueTape T 1 (List.replicate a false))) 1=
      cfg T 2 (a+2) 1 a (queueTape T 1 []) (tally T a) := by simpa [iter,tally] using delimiter_step T a F hV
  rw [hd,iter_add]
  have hr:=right_scan T a (a+1) (2*a) F (by omega) ha
  rw [show a+1+1=a+2 by omega,show a+1+2*a+1=F.length+1 by omega] at hr
  rw [hr,iter_add]
  have he:iter (step .decision (some nativeCode) F) (cfg T 2 (F.length+1) 1 a (queueTape T 1 []) (tally T a)) 1=
      cfg T 3 F.length 1 a (queueTape T 1 []) (tally T a) := by simpa [iter] using end_step T a F ha
  rw [he,hL,iter_add,leaf_scan T a a F hV le_rfl hT]
  have he':3*a+1-a=2*a+1 := by omega
  rw [he',Nat.sub_self]
  change iter (step .decision (some nativeCode) F)
    (cfg T 3 (2*a+1) (a+1) 0 (queueTape T 1 (inputLeavesReverse a F)) (tally T a)) 2=_
  rw [leaf_handoff T a F hV]
  unfold gateCfg queueStart
  rw [gateQueue_initial _ _ ha,show a-1-(a-1)=0 by omega]
  have hlen:(inputLeavesReverse a F).length=a := by simp [inputLeavesReverse]
  rw [hlen]
  simp only [Nat.mul_zero,Nat.add_zero]
  rw [show a+2+(a-1)=2*a+1 by omega,show 1+a=a+1 by omega,show a-(a-1)+1=2 by omega]

theorem gateCfg_step (T a v : Nat) (F : PaperI.Native.Bits) (hV:ValidAt a (mark F)) (hv:0<v) (hva:v<a) (hT:2*a≤T) :
    iter (step .decision (some nativeCode) F) (gateCfg T a F v) (2*v+5)=gateCfg T a F (v-1) := by
  let k:=queueStart a v
  let label:=F.getD (a+1+v) false
  let h:=a+2+v
  let l:=a-v+1
  have hL:=valid_raw_length F a hV
  have hn:=gateQueue_length a F v
  cases H:gateQueue a F v with
  | nil=>simp [H] at hn
  | cons x tail=>
    cases tail with
    | nil=>simp [H] at hn;omega
    | cons y xs=>
      have hlen:xs.length=v-1 := by simp [H] at hn;omega
      have hk:0<k := by unfold k queueStart;omega
      have hK:k+xs.length+2≤T := by unfold k queueStart;omega
      have hla:l≤a := by unfold l;omega
      have hl:0<l := by unfold l;omega
      have hh:0<h := by unfold h;omega
      have hF:h≤F.length := by unfold h;omega
      have hx:F.getD (h-1) false=label := by unfold h label;rw [show a+2+v-1=a+1+v by omega]
      have hmain:=actual_gate T a l h k F x y xs label hk hK hla hl hh hF hx
      have he:2*xs.length+7=2*v+5 := by omega
      rw [he] at hmain
      unfold gateCfg
      rw [H]
      change iter (step .decision (some nativeCode) F)
        (cfg T 5 h (k+(x::y::xs).length) l (queueTape T k (x::y::xs)) (tally T a)) (2*v+5)=_
      rw [hmain]
      have hq:=gateQueue_step a F v hv hva
      rw [H] at hq
      change xs++[gateResult label x y]=gateQueue a F (v-1) at hq
      rw [←hq]
      have hK':queueStart a (v-1)=k+2 := by unfold k queueStart;omega
      rw [hK']
      simp [h,l,List.length_append,hlen]
      congr 1 <;> omega

theorem gate_loop (T a v : Nat) (F : PaperI.Native.Bits) (hV:ValidAt a (mark F)) (hva:v<a) (hT:2*a≤T) :
    iter (step .decision (some nativeCode) F) (gateCfg T a F v) (v*v+6*v)=gateCfg T a F 0 := by
  induction v with
  | zero=>rfl
  | succ v ih=>
    rw [show (v+1)*(v+1)+6*(v+1)=(2*(v+1)+5)+(v*v+6*v) by ring,iter_add,
      gateCfg_step T a (v+1) F hV (by omega) hva hT]
    simp only [Nat.add_sub_cancel]
    exact ih (by omega)

theorem finish_root (T a : Nat) (F : PaperI.Native.Bits) (hV:ValidAt a (mark F)) :
    (iter (step .decision (some nativeCode) F) (gateCfg T a F 0) 2).state=
      (if heapValue a F 1 then Q else Q+1) := by
  let b:=heapValue a F 1
  let k:=queueStart a 0
  have hL:=valid_raw_length F a hV
  have ha:0<a := hV.1
  have hA:(queueTape T k [b]).getD (k+1) 0=0 := queueTape_after _ _ _ _ (by simp)
  have hsA:(queueTape T k [b]).set (k+1) 0=queueTape T k [b] := by rw [←hA,set_same]
  have hsB:(tally T a).set (a+1) 0=tally T a := by rw [←tally_end T a,set_same]
  unfold gateCfg
  rw [gateQueue_root]
  change (iter (step .decision (some nativeCode) F)
    (cfg T 5 (a+2) (k+1) (a+1) (queueTape T k [b]) (tally T a)) 2).state=_
  have h1:iter (step .decision (some nativeCode) F) (cfg T 5 (a+2) (k+1) (a+1) (queueTape T k [b]) (tally T a)) 1=
      cfg T 16 (a+2) k (a+1) (queueTape T k [b]) (tally T a) := by
    simp only [iter]
    rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,tally_end]
    simp [actRaw,moveInput,moveHead,hsA,hsB,Nat.min_eq_right (show a+2≤F.length+1 by omega)]
  rw [show 2=1+1 by decide,iter_add,h1]
  have hA':(queueTape T k [b]).getD k 0=digit b := by simpa using queueTape_bit T k [b] 0 (by simp)
  simp only [iter]
  rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA',tally_end]
  cases hb:b <;> simp [b,hb,actRaw,digit,bitNat,cfg]


/-- The raw cell read by the physical machine equals the marked-word
logical field at every legal heap address. -/
theorem heapValue_mark (a : Nat) (F : PaperI.Native.Bits) (v : Nat) (hL:F.length=3*a+1) (hv:0<v) (hva:v<2*a) :
    heapValue a F v=heapValue a (mark F) v := by
  by_cases H:a≤v
  · let j:=v-a
    have he:v=a+j := by unfold j;omega
    rw [he,heapValue_leaf _ _ _ (by omega),heapValue_leaf _ _ _ (by omega)]
    rw [mark_getD_data (by unfold j;omega)]
  · rw [heapValue_gate _ _ _ hv (by omega),heapValue_gate _ _ _ hv (by omega),
      mark_getD_data (by omega),heapValue_mark a F (2*v) hL (by omega) (by omega),
      heapValue_mark a F (2*v+1) hL (by omega) (by omega)]
termination_by a-v

theorem actual_native_mfv_elapsed (T a : Nat) (F : PaperI.Native.Bits) (hV:ValidAt a (mark F)) (hT:2*a≤T) :
    (iter (step .decision (some nativeCode) F) (initial .decision (some nativeCode) T) (a*a+8*a+2)).state=
      (if heapValue a (mark F) 1 then Q else Q+1) := by
  have ha:0<a := hV.1
  have ht:a*a+8*a+2=(4*a+5)+((a-1)*(a-1)+6*(a-1)+2) := by
    have he:a-1+1=a := by omega
    nlinarith
  rw [ht,iter_add,load_all T a F hV (by omega),iter_add,gate_loop T a (a-1) F hV (by omega) hT,
    finish_root T a F hV,heapValue_mark a F 1 (valid_raw_length _ _ hV) (by decide) (by omega)]

theorem actual_native_mfv_clock (a : Nat) (F : PaperI.Native.Bits) (hV:ValidAt a (mark F)) :
    a*a+8*a+2≤(F.length+2)^2 := by
  rw [valid_raw_length _ _ hV]
  nlinarith

theorem actual_native_mfv_first (a : Nat) (F : PaperI.Native.Bits) (hV:ValidAt a (mark F)) :
    ∃ t cs,firstTerminalRows .decision nativeCode F t cs ∧
      (cs.getD t (initial .decision (some nativeCode) t)).state=
        (if heapValue a (mark F) 1 then nativeCode.q else nativeCode.q+1) ∧ t≤(F.length+2)^2 := by
  classical
  let T:=(F.length+2)^2
  let t:=a*a+8*a+2
  let run:=step .decision (some nativeCode) F
  let c:=initial .decision (some nativeCode) T
  have hT:2*a≤T := by unfold T;rw [valid_raw_length _ _ hV];nlinarith
  have htT:t≤T := actual_native_mfv_clock a F hV
  have hqcode:nativeCode.q=Q := rfl
  have hterm:(iter run c t).state=(if heapValue a (mark F) 1 then nativeCode.q else nativeCode.q+1) := by
    rw [hqcode]
    exact actual_native_mfv_elapsed T a F hV hT
  have hqt:nativeCode.q≤(iter run c t).state := by rw [hterm];split <;> omega
  have hex:∃ u,nativeCode.q≤(iter run c u).state := ⟨t,hqt⟩
  let j:=Nat.find hex
  have hj:j≤t := Nat.find_min' hex hqt
  have hjterm:nativeCode.q≤(iter run c j).state := Nat.find_spec hex
  have hjlive (n : Nat) (hn:n<j) : (iter run c n).state<nativeCode.q := Nat.lt_of_not_ge (Nat.find_min hex hn)
  have hjpos:0<j := by
    by_contra hn
    have he:j=0 := by omega
    have hh:=hjterm
    rw [he,iter] at hh
    change nativeCode.q≤(initial .decision (some nativeCode) T).state at hh
    unfold nativeCode at hh
    rw [initial_cfg spec] at hh
    exact (by decide:¬Q≤0) hh
  have hfrozen:∀ n,iter run (iter run c j) n=iter run c j := by
    intro n
    induction n with
    | zero=>simp only [iter]
    | succ n ih=>simp only [iter,ih];exact terminal_frozen (k:=.decision) (C:=nativeCode) (F:=F) (c:=iter run c j) hjterm
  have hlast:(iter run c j).state=(if heapValue a (mark F) 1 then nativeCode.q else nativeCode.q+1) := by
    have he:iter run c t=iter run c j := by rw [show t=j+(t-j) by omega,iter_add,hfrozen]
    rw [←he,hterm]
  let cs:=makeChain run (initial .decision (some nativeCode) j) j
  have hpad (n : Nat) (hn:n≤j) :
      (iter run (initial .decision (some nativeCode) j) n).state=(iter run c n).state := by
    rw [PaperI.NativeSATSolve.iter_eq_iterate,PaperI.NativeSATSolve.iter_eq_iterate]
    have hh:=pad_iterate .decision nativeCode F j (T-j) n native_parses hn
    rw [show j+(T-j)=T by omega] at hh
    exact (congrArg Config.state hh).symm
  have hrows:RowsSem .decision (some nativeCode) F j cs :=
    (checkRows_exact _ _ _ _ _).mp ((checkRows_exact _ _ _ _ _).mpr
      ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩)
  have hrow (n : Nat) (hn:n≤j) : (cs.getD n (initial .decision (some nativeCode) j)).state=(iter run c n).state := by
    unfold cs
    rw [makeChain_getD_at _ _ _ _ _ hn,←iter_chain,hpad n hn]
  have hfinal:(cs.getD j (initial .decision (some nativeCode) j)).state=
      (if heapValue a (mark F) 1 then nativeCode.q else nativeCode.q+1) := (hrow j le_rfl).trans hlast
  refine ⟨j,cs,⟨hrows,hjpos,?_,?_⟩,hfinal,hj.trans htT⟩
  · intro n hn;rw [hrow n hn.le];exact hjlive n hn
  · rw [hfinal];split <;> simp

theorem native_clock_mfv : NativeClockMFV := by
  let E:stdCanonical.Str:=⟨nativeWord,by unfold nativeWord;exact marked_canon _⟩
  refine ⟨E,nativeCode,2,native_parses,by decide,?_⟩
  intro F a hV
  obtain ⟨t,cs,hf,hv,ht⟩:=actual_native_mfv_first a F hV
  exact ⟨heapValue a (mark F) 1,t,cs,hf,hv,ht,Iff.rfl⟩

theorem actual_mfv_independent (p : Nat) [Fact p.Prime] :
    (¬ATG.TwoSorted.FullFormula.Provable (PaperI.AdviceTheory.theory p ATG.GuardedSubpowerDiagonal.subpowerGuards) MFVTDec∧
     ¬ATG.TwoSorted.FullFormula.Provable (PaperI.AdviceTheory.theory p ATG.GuardedSubpowerDiagonal.subpowerGuards) (.not MFVTDec))∧
    (¬ATG.TwoSorted.FullFormula.Provable (PaperI.AdviceTheory.theory p ATG.GuardedSubpowerDiagonal.subpowerGuards) MFVUDec∧
     ¬ATG.TwoSorted.FullFormula.Provable (PaperI.AdviceTheory.theory p ATG.GuardedSubpowerDiagonal.subpowerGuards) (.not MFVUDec)) :=
  MFV_independent_of_native p native_clock_mfv

#print axioms load_all
#print axioms gateCfg_step
#print axioms gate_loop
#print axioms finish_root
#print axioms heapValue_mark
#print axioms actual_native_mfv_elapsed
#print axioms actual_native_mfv_clock
#print axioms actual_native_mfv_first
#print axioms native_clock_mfv
#print axioms actual_mfv_independent
end
end PaperI.MFV.NativeSolver
