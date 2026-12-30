import Bridge
import R2161
import PaperI
import Clock
namespace D2186Std
open PaperI PaperI.Native
open ATG.BinaryPVFormation ATG.BinaryPVCut R2161 R2121
set_option maxHeartbeats 4000000

theorem decodeHot_rows {T : Nat} {W : List Bits} {vs : List Nat}
    (h : decodeList (decodeHot (T+1)) W=some vs) :
    W=vs.map (oneHot (T+1)) := by
  induction W generalizing vs with
  | nil => simp [decodeList] at h; subst vs; rfl
  | cons w ws ih =>
    cases hv : decodeHot (T+1) w with
    | none => simp [decodeList,hv] at h
    | some i =>
      cases hs : decodeList (decodeHot (T+1)) ws with
      | none => simp [decodeList,hv,hs] at h
      | some js =>
        have he : i::js=vs := by simpa [decodeList,hv,hs] using h
        subst vs
        simp only [List.map_cons]
        rw [(decodeHot_exact.mp hv).2,ih hs]

theorem checked_values_unique (b T d : Nat) (vs : List Nat)
    (h : checkClockVals b T d vs=true) :
    vs=(List.range (d+1)).map (capped b T) := by
  obtain ⟨hlen,hzero,hstep,hend⟩ := (checkClockVals_exact b T d vs).mp h
  have hav : ∀ i, i≤d → vs.getD i 0=capped b T i := by
    intro i
    induction i with
    | zero => intro _; exact hzero
    | succ i ih =>
      intro hi
      rw [show vs.getD (i+1) 0=min T (b*vs.getD i 0) from hstep i (by omega),
          capped,ih (by omega)]
  apply List.ext_getElem
  · simpa using hlen
  · intro n h1 h2
    have h := hav n (by omega)
    simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem h1,
      List.getElem_map,List.getElem_range] using h

theorem historical_packet_unique (b T d : Nat) (w : Bits)
    (h : checkPackedClock b T d w=true) :
    w = ROOT2151.makePaidClock b T d := by
  unfold checkPackedClock at h
  cases hp : unpackClock T d w with
  | none => simp [hp] at h
  | some W =>
    cases hv : decodeList (decodeHot (T+1)) W with
    | none => simp [hp,hv] at h
    | some vs =>
      have hcheck : checkClockVals b T d vs=true := by simpa [hp,hv] using h
      have he := decodeHot_rows hv
      rw [checked_values_unique b T d vs hcheck] at he
      unfold unpackClock at hp
      cases hm : unmark w with
      | none => simp [hm] at hp
      | some v =>
        have hue : (clockCodec T d).decode v = some W := by simpa [hm] using hp
        have hv' := ((clockCodec T d).exact_decode v W).mp hue
        rw [unmark_exact hm,←hv'.2]
        unfold ROOT2151.makePaidClock packClock
        rw [he]

theorem historical_packet_iff (b T d : Nat) (w : Bits) (ht:1≤T) :
    checkPackedClock b T d w=true ↔
    w=ROOT2151.makePaidClock b T d ∧ capped b T d=T := by
  constructor
  · intro h
    exact ⟨historical_packet_unique _ _ _ _ h,ROOT2151.actual_packed_cap h⟩
  · rintro ⟨rfl,h⟩
    exact ROOT2151.makePaidClock_accept b T d ht h

theorem historical_equation_checker (q b y T p : Nat) (w : Bits)
    (ht : 1≤T) (hq : q.size=p.size+1) (hy : y.size=T+1) :
    checkPackedClock b T p.size w=true ↔
    w=numWord (evalCode packCode ![q,b,y,T]) ∧
    evalCode D2034.paidCode ![p,b,T]=T := by
  rw [historical_packet_iff _ _ _ _ ht,original_packClock_exact _ _ _ _ _ ht hq hy]
  have he : packClock T p.size (historicalRows b T (p.size+1)) =
      ROOT2151.makePaidClock b T p.size := by
    simp [ROOT2151.makePaidClock,historicalRows,List.map_map,Function.comp_def]
  rw [he]
  -- old numerical paid evaluator from R2153
  rw [R2153.paid_iter_exact _ _ _ ht,recurrence_capped]

def numericClockCheck (q b y T W : Nat) : Bool :=
  decide (W=evalCode packCode ![q,b,y,T]) &&
  decide (evalCode D2034.paidCode ![q/2,b,T]=T)

theorem numericClockCheck_exact (q b y T W : Nat) (ht:1≤T) (hq:q≠0)
    (hy:y.size=T+1) :
    numericClockCheck q b y T W=true ↔
      checkPackedClock b T (q/2).size (numWord W)=true := by
  have hs : q.size=(q/2).size+1 := R2137.sizeHalf q hq
  rw [historical_equation_checker q b y T (q/2) _ ht hs hy]
  unfold numericClockCheck
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h
    exact ⟨congrArg numWord h.1,h.2⟩
  · intro h
    exact ⟨by simpa [numericRoundtrip] using congrArg wordNum h.1,h.2⟩

def numericFrameValue (q b y T W : Nat) : Nat :=
  evalCode ATG.BinaryPVCompare.eqCode ![W,evalCode packCode ![q,b,y,T]] *
  evalCode ATG.BinaryPVCompare.eqCode ![evalCode D2034.paidCode ![q/2,b,T],T]

theorem exact_formed_clock_frame (q b y T W : Nat) (ht:1≤T) (hq:q≠0)
    (hy:y.size=T+1) :
    numericFrameValue q b y T W=1 ↔
      checkPackedClock b T (q/2).size (numWord W)=true := by
  rw [←numericClockCheck_exact q b y T W ht hq hy]
  unfold numericFrameValue numericClockCheck
  rw [R2153.eq_exact,R2153.eq_exact]
  split <;> split <;> simp_all

-- Exact formed five-input Code, matching Frame.lean's oldEq term tree.
open ATG.BinaryPVBaseAxioms in
def frameClockCode : Code 5 := .compose
  (mulT (binary ATG.BinaryPVCompare.eqCode (.var 4)
    (.app packCode ![.var 0,.var 1,.var 2,.var 3]))
    (binary ATG.BinaryPVCompare.eqCode
      (.app D2034.paidCode ![mspT (.var 0) C1,.var 1,.var 3]) (.var 3)))

theorem frameClockCode_eval (q b y T W : Nat) :
    evalCode frameClockCode ![q,b,y,T,W]=numericFrameValue q b y T W := by
  unfold frameClockCode numericFrameValue
  rw [evalCode]
  unfold mulT binary
  rw [evalTerm,evalCode]
  have h : msp q 1=q/2 := by change q >>> 1=q/2; rw [Nat.shiftRight_eq_div_pow]
  -- The concrete Fin.cases argument vectors reduce to these values.
  change evalCode ATG.BinaryPVCompare.eqCode _ * evalCode ATG.BinaryPVCompare.eqCode _ = _
  congr 1
  · congr 1
    funext j
    have hj:j=0∨j=1:=by omega
    rcases hj with rfl|rfl
    · rfl
    · change evalTerm (.app packCode ![.var 0,.var 1,.var 2,.var 3]) ![q,b,y,T,W] = evalCode packCode ![q,b,y,T]
      rw [evalTerm]
      congr 1
      funext i
      have hi:i=0∨i=1∨i=2∨i=3:=by omega
      rcases hi with rfl|rfl|rfl|rfl <;> rfl
  · congr 1
    funext j
    have hj:j=0∨j=1:=by omega
    rcases hj with rfl|rfl
    · change evalTerm (.app D2034.paidCode ![mspT (.var 0) C1,.var 1,.var 3]) ![q,b,y,T,W] = evalCode D2034.paidCode ![q/2,b,T]
      rw [evalTerm]
      congr 1
      funext i
      have hi:i=0∨i=1∨i=2:=by omega
      rcases hi with rfl|rfl|rfl
      · change msp q 1=q/2
        exact h
      · rfl
      · rfl
    · rfl

theorem exact_clock_code (q b y T W : Nat) (ht:1≤T) (hq:q≠0)
    (hy:y.size=T+1) :
    evalCode frameClockCode ![q,b,y,T,W]=1 ↔
      checkPackedClock b T (q/2).size (numWord W)=true := by
  rw [frameClockCode_eval,exact_formed_clock_frame _ _ _ _ _ ht hq hy]

#print axioms frameClockCode_eval
#print axioms exact_clock_code
#print axioms exact_formed_clock_frame
#print axioms numericClockCheck_exact
#print axioms decodeHot_rows
#print axioms checked_values_unique
#print axioms historical_packet_unique
#print axioms historical_packet_iff
#print axioms historical_equation_checker
end D2186Std
