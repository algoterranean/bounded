import PaperIMFVNativeLoad

/-! Actual physical gate processing. Rewind the contiguous queue,
erase the two oldest child values, and append one actual AND/OR result
at the first blank tail. All head movements are native steps. -/
namespace PaperI.MFV.NativeSolver
open PaperI.Native PaperI.NativeSATTape PaperI.NativeFormula
open ATG.PaperII.PCMDecisionTwin
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false

def rewindState (label : Bool) : Nat := if label then 7 else 6
def firstPopState (label : Bool) : Nat := if label then 9 else 8
def secondPopState (label x : Bool) : Nat := 10+2*(if label then 1 else 0)+(if x then 1 else 0)
def appendState (result : Bool) : Nat := if result then 15 else 14
def gateResult (label x y : Bool) : Bool := if label then x&&y else x||y

theorem rewind_digit (T a l h k i : Nat) (F : Bits) (xs : Bits) (label : Bool)
    (hi:i<xs.length) (hL:l≤a) (hl:0<l) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F
      (cfg T (rewindState label) h (k+i) l (queueTape T k xs) (tally T a))=
      cfg T (rewindState label) h (k+i-1) l (queueTape T k xs) (tally T a) := by
  have hA:=queueTape_bit T k xs i hi
  have hB:=tally_bit T a l hl hL
  have hsA:(queueTape T k xs).set (k+i) (digit (xs.getD i false))=queueTape T k xs := by rw [←hA,set_same]
  have hsB:(tally T a).set l 1=tally T a := by rw [←hB,set_same]
  rw [tick _ _ _ _ _ _ _ _ (by cases label <;> decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,hB]
  cases label <;> cases hx:xs.getD i false <;> rw [hx] at hsA <;> simp [digit,bitNat] at hsA <;> simp [rewindState,actRaw,hx,digit,bitNat,moveInput,moveHead,hsA,hsB,Nat.min_eq_right hh]

theorem rewind_to_blank (T a l h k i : Nat) (F : Bits) (xs : Bits) (label : Bool)
    (hi:i<xs.length) (hk:0<k) (hL:l≤a) (hl:0<l) (hh:h≤F.length+1) :
    iter (step .decision (some nativeCode) F)
      (cfg T (rewindState label) h (k+i) l (queueTape T k xs) (tally T a)) (i+1)=
      cfg T (rewindState label) h (k-1) l (queueTape T k xs) (tally T a) := by
  induction i with
  | zero=>simpa [iter] using rewind_digit T a l h k 0 F xs label hi hL hl hh
  | succ i ih=>
    rw [show i+1+1=1+(i+1) by omega,iter_add]
    have h1:iter (step .decision (some nativeCode) F)
      (cfg T (rewindState label) h (k+(i+1)) l (queueTape T k xs) (tally T a)) 1=
      cfg T (rewindState label) h (k+i) l (queueTape T k xs) (tally T a) := by
        simpa [iter,show k+(i+1)-1=k+i by omega] using rewind_digit T a l h k (i+1) F xs label hi hL hl hh
    rw [h1,ih (by omega)]

theorem enter_pop (T a l h k : Nat) (F : Bits) (xs : Bits) (label : Bool)
    (hk:0<k) (hL:l≤a) (hl:0<l) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F
      (cfg T (rewindState label) h (k-1) l (queueTape T k xs) (tally T a))=
      cfg T (firstPopState label) h k l (queueTape T k xs) (tally T a) := by
  have hA:=queueTape_before T k xs (k-1) (by omega)
  have hB:=tally_bit T a l hl hL
  have hsA:(queueTape T k xs).set (k-1) 0=queueTape T k xs := by rw [←hA,set_same]
  have hsB:(tally T a).set l 1=tally T a := by rw [←hB,set_same]
  rw [tick _ _ _ _ _ _ _ _ (by cases label <;> decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,hB]
  cases label <;> simp [rewindState,firstPopState,actRaw,moveInput,moveHead,hsA,hsB,Nat.min_eq_right hh,show k-1+1=k by omega]

theorem pop_first (T a l h k : Nat) (F : Bits) (x : Bool) (xs : Bits) (label : Bool)
    (hL:l≤a) (hl:0<l) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F
      (cfg T (firstPopState label) h k l (queueTape T k (x::xs)) (tally T a))=
      cfg T (secondPopState label x) h (k+1) l (queueTape T (k+1) xs) (tally T a) := by
  have hA:(queueTape T k (x::xs)).getD k 0=digit x := by simpa using queueTape_bit T k (x::xs) 0 (by simp)
  have hB:=tally_bit T a l hl hL
  have hsB:(tally T a).set l 1=tally T a := by rw [←hB,set_same]
  rw [tick _ _ _ _ _ _ _ _ (by cases label <;> decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,hB]
  cases label <;> cases x <;> simp [firstPopState,secondPopState,actRaw,digit,bitNat,moveInput,moveHead,queueTape_pop,hsB,Nat.min_eq_right hh]

theorem pop_second (T a l h k : Nat) (F : Bits) (x y : Bool) (xs : Bits) (label : Bool)
    (hL:l≤a) (hl:0<l) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F
      (cfg T (secondPopState label x) h k l (queueTape T k (y::xs)) (tally T a))=
      cfg T (appendState (gateResult label x y)) h (k+1) l (queueTape T (k+1) xs) (tally T a) := by
  have hA:(queueTape T k (y::xs)).getD k 0=digit y := by simpa using queueTape_bit T k (y::xs) 0 (by simp)
  have hB:=tally_bit T a l hl hL
  have hsB:(tally T a).set l 1=tally T a := by rw [←hB,set_same]
  rw [tick _ _ _ _ _ _ _ _ (by cases label <;> cases x <;> decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,hB]
  cases label <;> cases x <;> cases y <;> simp [secondPopState,appendState,gateResult,actRaw,digit,bitNat,moveInput,moveHead,queueTape_pop,hsB,Nat.min_eq_right hh]

theorem append_scan_step (T a l h k i : Nat) (F : Bits) (xs : Bits) (b : Bool)
    (hi:i<xs.length) (hL:l≤a) (hl:0<l) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F
      (cfg T (appendState b) h (k+i) l (queueTape T k xs) (tally T a))=
      cfg T (appendState b) h (k+i+1) l (queueTape T k xs) (tally T a) := by
  have hA:=queueTape_bit T k xs i hi
  have hB:=tally_bit T a l hl hL
  have hsA:(queueTape T k xs).set (k+i) (digit (xs.getD i false))=queueTape T k xs := by rw [←hA,set_same]
  have hsB:(tally T a).set l 1=tally T a := by rw [←hB,set_same]
  rw [tick _ _ _ _ _ _ _ _ (by cases b <;> decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,hB]
  cases b <;> cases hx:xs.getD i false <;> rw [hx] at hsA <;> simp [digit,bitNat] at hsA <;> simp [appendState,actRaw,hx,digit,bitNat,moveInput,moveHead,hsA,hsB,Nat.min_eq_right hh]

theorem append_scan (T a l h k i n : Nat) (F : Bits) (xs : Bits) (b : Bool)
    (hi:i+n≤xs.length) (hL:l≤a) (hl:0<l) (hh:h≤F.length+1) :
    iter (step .decision (some nativeCode) F)
      (cfg T (appendState b) h (k+i) l (queueTape T k xs) (tally T a)) n=
      cfg T (appendState b) h (k+i+n) l (queueTape T k xs) (tally T a) := by
  induction n with
  | zero=>simp [iter]
  | succ n ih=>
    rw [iter_add,ih (by omega)]
    simpa [iter,Nat.add_assoc] using append_scan_step T a l h k (i+n) F xs b (by omega) hL hl hh

theorem append_value (T a l h k : Nat) (F : Bits) (xs : Bits) (b : Bool)
    (hT:k+xs.length≤T) (hL:l≤a) (hl:0<l) (hh:h≤F.length+1) :
    step .decision (some nativeCode) F
      (cfg T (appendState b) h (k+xs.length) l (queueTape T k xs) (tally T a))=
      cfg T 5 (h-1) (k+xs.length+1) (l+1) (queueTape T k (xs++[b])) (tally T a) := by
  have hA:=queueTape_after T k xs (k+xs.length) (Nat.le_refl _)
  have hB:=tally_bit T a l hl hL
  have hsB:(tally T a).set l 1=tally T a := by rw [←hB,set_same]
  have hsA:=queueTape_append T k xs b hT
  rw [tick _ _ _ _ _ _ _ _ (by cases b <;> decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,hB]
  cases b <;> simp [digit,bitNat] at hsA <;> simp [appendState,actRaw,digit,bitNat,moveInput,moveHead,hsA,hsB,Nat.min_eq_right (show h-1≤F.length+1 by omega)]

theorem choose_gate (T a l h k : Nat) (F : Bits) (xs : Bits) (label : Bool)
    (hL:l≤a) (hl:0<l) (hh:0<h) (hF:h≤F.length) (hx:F.getD (h-1) false=label) :
    step .decision (some nativeCode) F
      (cfg T 5 h (k+xs.length) l (queueTape T k xs) (tally T a))=
      cfg T (rewindState label) h (k+xs.length-1) l (queueTape T k xs) (tally T a) := by
  have hA:=queueTape_after T k xs (k+xs.length) (Nat.le_refl _)
  have hB:=tally_bit T a l hl hL
  have hsA:(queueTape T k xs).set (k+xs.length) 0=queueTape T k xs := by rw [←hA,set_same]
  have hsB:(tally T a).set l 1=tally T a := by rw [←hB,set_same]
  have hI:inputSymbol F h=digit label := by
    have he:h=h-1+1 := by omega
    rw [he,raw_data_symbol _ _ (by omega),hx]
  rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hI,hA,hB]
  cases label <;> simp [rewindState,actRaw,digit,bitNat,moveInput,moveHead,hsA,hsB,Nat.min_eq_right (show h≤F.length+1 by omega)]

/-- One complete gate has a fixed elapsed count: two scans of the
queue and five bookkeeping steps. -/
theorem actual_gate (T a l h k : Nat) (F : Bits) (x y : Bool) (xs : Bits) (label : Bool)
    (hk:0<k) (hT:k+xs.length+2≤T) (hL:l≤a) (hl:0<l) (hh:0<h) (hF:h≤F.length)
    (hx:F.getD (h-1) false=label) :
    iter (step .decision (some nativeCode) F)
      (cfg T 5 h (k+(x::y::xs).length) l (queueTape T k (x::y::xs)) (tally T a))
      (2*xs.length+7)=
      cfg T 5 (h-1) (k+xs.length+3) (l+1) (queueTape T (k+2) (xs++[gateResult label x y])) (tally T a) := by
  have hlens:(x::y::xs).length=xs.length+2 := by simp
  have hH:h≤F.length+1 := by omega
  rw [show 2*xs.length+7=1+((xs.length+2)+(1+(1+(1+(xs.length+1))))) by omega,iter_add]
  have h1:iter (step .decision (some nativeCode) F)
      (cfg T 5 h (k+(x::y::xs).length) l (queueTape T k (x::y::xs)) (tally T a)) 1=
      cfg T (rewindState label) h (k+(xs.length+1)) l (queueTape T k (x::y::xs)) (tally T a) := by
    simpa [iter,hlens,show k+(xs.length+2)-1=k+(xs.length+1) by omega] using choose_gate T a l h k F (x::y::xs) label hL hl hh hF hx
  rw [h1,iter_add,rewind_to_blank T a l h k (xs.length+1) F (x::y::xs) label (by rw [hlens];omega) hk hL hl hH]
  rw [iter_add]
  have h2:iter (step .decision (some nativeCode) F) (cfg T (rewindState label) h (k-1) l (queueTape T k (x::y::xs)) (tally T a)) 1=cfg T (firstPopState label) h k l (queueTape T k (x::y::xs)) (tally T a) :=
    by simpa [iter] using enter_pop T a l h k F (x::y::xs) label hk hL hl hH
  rw [h2,iter_add]
  have h3:iter (step .decision (some nativeCode) F) (cfg T (firstPopState label) h k l (queueTape T k (x::y::xs)) (tally T a)) 1=cfg T (secondPopState label x) h (k+1) l (queueTape T (k+1) (y::xs)) (tally T a) :=
    by simpa [iter] using pop_first T a l h k F x (y::xs) label hL hl hH
  rw [h3,iter_add]
  have h4:iter (step .decision (some nativeCode) F) (cfg T (secondPopState label x) h (k+1) l (queueTape T (k+1) (y::xs)) (tally T a)) 1=cfg T (appendState (gateResult label x y)) h (k+2) l (queueTape T (k+2) xs) (tally T a) :=
    by simpa [iter,Nat.add_assoc] using pop_second T a l h (k+1) F x y xs label hL hl hH
  rw [h4,iter_add]
  have hs:=append_scan T a l h (k+2) 0 xs.length F xs (gateResult label x y) (by omega) hL hl hH
  simp only [Nat.add_zero] at hs
  rw [hs]
  simpa [iter,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using append_value T a l h (k+2) F xs (gateResult label x y) (by omega) hL hl hH

#print axioms rewind_digit
#print axioms rewind_to_blank
#print axioms enter_pop
#print axioms pop_first
#print axioms pop_second
#print axioms append_scan_step
#print axioms append_scan
#print axioms append_value
#print axioms choose_gate
#print axioms actual_gate
end
end PaperI.MFV.NativeSolver
