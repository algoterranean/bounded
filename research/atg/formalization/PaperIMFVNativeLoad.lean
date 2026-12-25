import PaperIMFVNativeInit

/-! Native delimiter, physical input scan to end, and reverse copy of
exactly the leaf values onto the real queue tape. -/
namespace PaperI.MFV.NativeSolver
open PaperI.Native PaperI.NativeSATTape PaperI.NativeFormula PaperI.VirtualWordSyntax
open ATG.PaperII.PCMDecisionTwin
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 1800000
set_option linter.unusedSimpArgs false

def tally (T a : Nat) : List Nat := queueTape T 1 (List.replicate a false)

theorem tally_good (T a l : Nat) : (tally T a).getD l 0<3 := queueTape_good _ _ _ _

theorem tally_bit (T a l : Nat) (hl:0<l) (ha:l≤a) :
    (tally T a).getD l 0=1 := by
  have h:l-1<a := by omega
  have he:l=1+(l-1) := by omega
  unfold tally
  rw [he,queueTape_bit _ _ _ _ (by simpa using h)]
  simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,h,digit,bitNat]

theorem tally_origin (T a : Nat) : (tally T a).getD 0 0=0 :=
  queueTape_before _ _ _ _ (by decide)

theorem tally_end (T a : Nat) : (tally T a).getD (a+1) 0=0 :=
  queueTape_after _ _ _ _ (by simp;omega)

theorem valid_raw_length (F : Bits) (a : Nat) (hV:ValidAt a (mark F)) : F.length=3*a+1 := by
  have hh:=hV.2.1
  simp [mark] at hh
  omega

theorem valid_raw_header (F : Bits) (a j : Nat) (hV:ValidAt a (mark F)) (hj:j<a) :
    F.getD j false=true := by
  have hL:=valid_raw_length F a hV
  have h:=hV.2.2.2.2 j hj
  unfold bitAt at h
  rwa [mark_getD_data (by omega)] at h

theorem valid_raw_delimiter (F : Bits) (a : Nat) (hV:ValidAt a (mark F)) :
    F.getD a false=false := by
  have hL:=valid_raw_length F a hV
  have h:=hV.2.2.2.1
  unfold bitAt at h
  rw [mark_getD_data (by omega)] at h
  cases E:F.getD a false <;> simp_all

theorem delimiter_step (T a : Nat) (F : Bits) (hV:ValidAt a (mark F)) :
    step .decision (some nativeCode) F
      (cfg T 1 (a+1) 1 (a+1) (queueTape T 1 []) (tally T a))=
      cfg T 2 (a+2) 1 a (queueTape T 1 []) (tally T a) := by
  have hL:=valid_raw_length F a hV
  have hA:(queueTape T 1 []).getD 1 0=0 := queueTape_after _ _ _ _ (by simp)
  have hsA:(queueTape T 1 []).set 1 0=queueTape T 1 [] := by rw [←hA,set_same]
  have hsB:(tally T a).set (a+1) 0=tally T a := by rw [←tally_end T a,set_same]
  rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),
    raw_data_symbol _ _ (by omega),valid_raw_delimiter _ _ hV,hA,tally_end]
  simp [actRaw,digit,bitNat,moveInput,moveHead,hsA,hsB,Nat.min_eq_right (show a+2≤F.length+1 by omega),Nat.add_assoc]

theorem right_step (T a : Nat) (F : Bits) (j : Nat) (hj:j<F.length) (ha:0<a) :
    step .decision (some nativeCode) F
      (cfg T 2 (j+1) 1 a (queueTape T 1 []) (tally T a))=
      cfg T 2 (j+2) 1 a (queueTape T 1 []) (tally T a) := by
  have hA:(queueTape T 1 []).getD 1 0=0 := queueTape_after _ _ _ _ (by simp)
  have hsA:(queueTape T 1 []).set 1 0=queueTape T 1 [] := by rw [←hA,set_same]
  have hB:=tally_bit T a a ha (Nat.le_refl _)
  have hsB:(tally T a).set a 1=tally T a := by rw [←hB,set_same]
  rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),
    raw_data_symbol _ _ hj,hA,hB]
  cases h:F.getD j false <;> simp [h,actRaw,digit,bitNat,moveInput,moveHead,hsA,hsB,Nat.min_eq_right (show j+2≤F.length+1 by omega),Nat.add_assoc]

theorem right_scan (T a j n : Nat) (F : Bits) (hn:j+n≤F.length) (ha:0<a) :
    iter (step .decision (some nativeCode) F)
      (cfg T 2 (j+1) 1 a (queueTape T 1 []) (tally T a)) n=
      cfg T 2 (j+n+1) 1 a (queueTape T 1 []) (tally T a) := by
  induction n with
  | zero=>simp [iter]
  | succ n ih=>
    rw [iter_add,ih (by omega)]
    simpa [iter,Nat.add_assoc] using right_step T a F (j+n) (by omega) ha

theorem end_step (T a : Nat) (F : Bits) (ha:0<a) :
    step .decision (some nativeCode) F
      (cfg T 2 (F.length+1) 1 a (queueTape T 1 []) (tally T a))=
      cfg T 3 F.length 1 a (queueTape T 1 []) (tally T a) := by
  have hA:(queueTape T 1 []).getD 1 0=0 := queueTape_after _ _ _ _ (by simp)
  have hsA:(queueTape T 1 []).set 1 0=queueTape T 1 [] := by rw [←hA,set_same]
  have hB:=tally_bit T a a ha (Nat.le_refl _)
  have hsB:(tally T a).set a 1=tally T a := by rw [←hB,set_same]
  rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),
    input_at_end,hA,hB]
  simp [actRaw,moveInput,moveHead,hsA,hsB]

def leafPrefix (a : Nat) (F : Bits) (j : Nat) : Bits :=
  (List.range j).map (fun i=>F.getD (3*a-i) false)

theorem leafPrefix_length (a j : Nat) (F : Bits) : (leafPrefix a F j).length=j := by simp [leafPrefix]
theorem leafPrefix_snoc (a j : Nat) (F : Bits) :
    leafPrefix a F (j+1)=leafPrefix a F j++[F.getD (3*a-j) false] := by
  simp [leafPrefix,List.range_succ,List.map_append]

theorem leaf_step (T a j : Nat) (F : Bits) (hV:ValidAt a (mark F)) (hj:j<a) (hT:j<T) :
    step .decision (some nativeCode) F
      (cfg T 3 (3*a+1-j) (j+1) (a-j) (queueTape T 1 (leafPrefix a F j)) (tally T a))=
      cfg T 3 (3*a+1-(j+1)) (j+2) (a-(j+1))
        (queueTape T 1 (leafPrefix a F (j+1))) (tally T a) := by
  have hL:=valid_raw_length F a hV
  have hA:(queueTape T 1 (leafPrefix a F j)).getD (j+1) 0=0 :=
    queueTape_after _ _ _ _ (by rw [leafPrefix_length];omega)
  have hB:=tally_bit T a (a-j) (by omega) (by omega)
  have hsB:(tally T a).set (a-j) 1=tally T a := by rw [←hB,set_same]
  have hp:3*a-j+1=3*a+1-j := by omega
  have hset:=queueTape_append T 1 (leafPrefix a F j) (F.getD (3*a-j) false) (by rw [leafPrefix_length];omega)
  rw [leafPrefix_length,←leafPrefix_snoc] at hset
  have hset':(queueTape T 1 (leafPrefix a F j)).set (j+1) (digit (F.getD (3*a-j) false))=queueTape T 1 (leafPrefix a F (j+1))
    := by simpa [Nat.add_comm] using hset
  rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),
    ←hp,raw_data_symbol _ _ (by omega),hA,hB]
  cases hx:F.getD (3*a-j) false  <;> rw [hx] at hset' <;> simp [digit,bitNat] at hset' <;>
    simp [hx,actRaw,digit,bitNat,moveInput,moveHead,hL,hsB,hset',Nat.add_assoc,show a-j-1=a-(j+1) by omega]

theorem leaf_scan (T a j : Nat) (F : Bits) (hV:ValidAt a (mark F)) (hj:j≤a) (hT:j≤T) :
    iter (step .decision (some nativeCode) F)
      (cfg T 3 (3*a+1) 1 a (queueTape T 1 []) (tally T a)) j=
      cfg T 3 (3*a+1-j) (j+1) (a-j) (queueTape T 1 (leafPrefix a F j)) (tally T a) := by
  induction j with
  | zero=>rfl
  | succ j ih=>
    rw [iter_add,ih (by omega) (by omega)]
    simpa [iter,Nat.add_assoc] using leaf_step T a j F hV (by omega) (by omega)

theorem leaf_handoff (T a : Nat) (F : Bits) (hV:ValidAt a (mark F)) :
    iter (step .decision (some nativeCode) F)
      (cfg T 3 (2*a+1) (a+1) 0 (queueTape T 1 (inputLeavesReverse a F)) (tally T a)) 2=
      cfg T 5 (2*a+1) (a+1) 2 (queueTape T 1 (inputLeavesReverse a F)) (tally T a) := by
  have hL:=valid_raw_length F a hV
  have ha:0<a := hV.1
  have hlen:(inputLeavesReverse a F).length=a := by simp [inputLeavesReverse]
  have hA:(queueTape T 1 (inputLeavesReverse a F)).getD (a+1) 0=0 :=
    queueTape_after _ _ _ _ (by rw [hlen];omega)
  have hsA:(queueTape T 1 (inputLeavesReverse a F)).set (a+1) 0=queueTape T 1 (inputLeavesReverse a F) := by rw [←hA,set_same]
  have hsB:(tally T a).set 0 0=tally T a := by have hh:=set_same (tally T a) 0;rw [tally_origin] at hh;exact hh
  have h1:step .decision (some nativeCode) F
      (cfg T 3 (2*a+1) (a+1) 0 (queueTape T 1 (inputLeavesReverse a F)) (tally T a))=
      cfg T 4 (2*a+1) (a+1) 1 (queueTape T 1 (inputLeavesReverse a F)) (tally T a) := by
    rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,tally_origin]
    simp [actRaw,moveInput,moveHead,hsA,hsB,Nat.min_eq_right (show 2*a+1≤F.length+1 by omega)]
  have hB:=tally_bit T a 1 (by decide) (by omega)
  have hsB':(tally T a).set 1 1=tally T a := by have hh:=set_same (tally T a) 1;rw [hB] at hh;exact hh
  have h2:step .decision (some nativeCode) F
      (cfg T 4 (2*a+1) (a+1) 1 (queueTape T 1 (inputLeavesReverse a F)) (tally T a))=
      cfg T 5 (2*a+1) (a+1) 2 (queueTape T 1 (inputLeavesReverse a F)) (tally T a) := by
    rw [tick _ _ _ _ _ _ _ _ (by decide) (queueTape_good _ _ _ _) (tally_good _ _ _),hA,hB]
    simp [actRaw,moveInput,moveHead,hsA,hsB',Nat.min_eq_right (show 2*a+1≤F.length+1 by omega)]
  simp only [show 2=1+1 by decide,iter_add,iter]
  rw [h1,h2]

#print axioms tally_good
#print axioms tally_bit
#print axioms tally_origin
#print axioms tally_end
#print axioms valid_raw_length
#print axioms valid_raw_header
#print axioms valid_raw_delimiter
#print axioms delimiter_step
#print axioms right_step
#print axioms right_scan
#print axioms end_step
#print axioms leafPrefix_length
#print axioms leafPrefix_snoc
#print axioms leaf_step
#print axioms leaf_scan
#print axioms leaf_handoff
end
end PaperI.MFV.NativeSolver
