import PaperIDFACountPHP
import PaperIDFAErrorProfile
import StandardV0

namespace PaperI.RelDFA
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATGPaperIIIV0Arith
open ATG.StandardV0 ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 3500000

theorem literal_all_error_reversals (M : Model) (B : Satisfies M V0.Axiom)
    (n : NEnv M) (s : SEnv M) :
    (Holds M n s WFinFormula↔Holds M n s RUNFormula)∧
    (Holds M n s (WLFormula false)↔Holds M n s RUNFormula)∧
    (Holds M n s (WLFormula true)↔Holds M n s RUNFormula)∧
    (Holds M n s RUNFormula↔Holds M n s SinglePathFormula) := by
  let F:=basic_facts M B s
  refine ⟨?_,?_,?_,literal_run_iff_singlepath F B s M B n s⟩
  · rw [wfin_sentence_sem,run_sentence_sem,wfin_exact_profile M B s]
    exact ⟨And.left,fun R=>⟨R,run_implies_php F B s R⟩⟩
  · rw [wl_sentence_sem,run_sentence_sem]
    exact ⟨wl_implies_run F B s false,fun R=>run_and_php_imply_wl M B s false ⟨R,run_implies_php F B s R⟩⟩
  · rw [wl_sentence_sem,run_sentence_sem]
    exact ⟨wl_implies_run F B s true,fun R=>run_and_php_imply_wl M B s true ⟨R,run_implies_php F B s R⟩⟩

theorem std_row_pack (m h : Nat) (a : Nat→Nat) (ha:∀ i≤h,a i<m) :
    ∃ H : stdCanonical.Str,
      stdCanonical.le (stdCanonical.length H) ((h+1)*m)∧
      ∀ i r : Nat,i ≤ h → r < m → (row stdCanonical m i r H↔r=a i) := by
  let raw:List Bool := (List.range ((h+1)*m)).map (fun j=>decide (j%m=a (j/m)))
  let H:stdCanonical.Str := ⟨trim raw,trim_canon raw⟩
  refine ⟨H,?_,?_⟩
  · change (trim raw).length≤(h+1)*m
    exact (trim_length raw).trans (by simp [raw])
  · intro i r hi hr
    have hm:0<m := by omega
    have hBound:i*m+r<(h+1)*m := by
      have hmul:=Nat.mul_le_mul_right m (show i+1≤h+1 by omega)
      rw [Nat.add_mul,Nat.one_mul] at hmul
      omega
    have hDiv:(i*m+r)/m=i := by rw [Nat.mul_comm i m,Nat.mul_add_div hm,Nat.div_eq_of_lt hr,Nat.add_zero]
    have hMod:(i*m+r)%m=r := by rw [Nat.mul_comm i m,Nat.mul_add_mod,Nat.mod_eq_of_lt hr]
    change rawBit (i*m+r) (trim raw)↔_
    rw [trim_bit]
    unfold rawBit raw
    simp [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hBound,hDiv,hMod]

theorem standard_run : RUN stdCanonical := by
  classical
  intro m s D0 D1 A hv h X hX
  change Nat at m s h
  let d0 : Fin m→Fin m := fun i=>
    let u:=Classical.choose ((hv.2.2.2.2 i.val ⟨i.isLt.le,i.isLt.ne⟩).1)
    ⟨u,Nat.lt_of_le_of_ne (Classical.choose_spec ((hv.2.2.2.2 i.val ⟨i.isLt.le,i.isLt.ne⟩).1)).1.1
      (Classical.choose_spec ((hv.2.2.2.2 i.val ⟨i.isLt.le,i.isLt.ne⟩).1)).1.2⟩
  let d1 : Fin m→Fin m := fun i=>
    let u:=Classical.choose ((hv.2.2.2.2 i.val ⟨i.isLt.le,i.isLt.ne⟩).2)
    ⟨u,Nat.lt_of_le_of_ne (Classical.choose_spec ((hv.2.2.2.2 i.val ⟨i.isLt.le,i.isLt.ne⟩).2)).1.1
      (Classical.choose_spec ((hv.2.2.2.2 i.val ⟨i.isLt.le,i.isLt.ne⟩).2)).1.2⟩
  have hd0 (i:Fin m) : row stdCanonical m i.val (d0 i).val D0 :=
    (Classical.choose_spec ((hv.2.2.2.2 i.val ⟨i.isLt.le,i.isLt.ne⟩).1)).2.1
  have hd1 (i:Fin m) : row stdCanonical m i.val (d1 i).val D1 :=
    (Classical.choose_spec ((hv.2.2.2.2 i.val ⟨i.isLt.le,i.isLt.ne⟩).2)).2.1
  let path : Nat→Fin m := fun i=>Nat.rec ⟨s,Nat.lt_of_le_of_ne hv.1.1 hv.1.2⟩
    (fun t u=>if stdCanonical.bit t X then d1 u else d0 u) i
  obtain ⟨H,hLen,hRow⟩:=std_row_pack m h (fun i=>(path i).val) (fun i _=>(path i).isLt)
  refine ⟨H,hLen,(hRow 0 s (Nat.zero_le _) (Nat.lt_of_le_of_ne hv.1.1 hv.1.2)).mpr rfl,?_,?_⟩
  · intro t ht
    change Nat at t
    change t≤h at ht
    refine ⟨(path t).val,⟨(path t).isLt.le,(path t).isLt.ne⟩,
      (hRow _ _ ht (path t).isLt).mpr rfl,?_⟩
    intro v hv' hV
    exact (hRow _ _ ht (Nat.lt_of_le_of_ne hv'.1 hv'.2)).mp hV
  · intro t ht u hu v hv' hU hV
    change Nat at t u v
    have ht':t<h := Nat.lt_of_le_of_ne ht.1 ht.2
    have hEqU:u=(path t).val := (hRow _ _ ht'.le (Nat.lt_of_le_of_ne hu.1 hu.2)).mp hU
    have hEqV:v=(path (t+1)).val := (hRow (t+1) v (Nat.succ_le_of_lt ht') (Nat.lt_of_le_of_ne hv'.1 hv'.2)).mp hV
    rw [hEqU,hEqV]
    have hNext:path (t+1)=(if stdCanonical.bit t X then d1 (path t) else d0 (path t)) := rfl
    rw [hNext]
    constructor
    · intro hB;rw [if_pos hB];exact hd1 _
    · intro hB;rw [if_neg hB];exact hd0 _

theorem standard_literal_error_truth (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s WFinFormula∧Holds stdCanonical n s (WLFormula false)∧
      Holds stdCanonical n s (WLFormula true)∧Holds stdCanonical n s RUNFormula∧
      Holds stdCanonical n s SinglePathFormula := by
  have hR: Holds stdCanonical n s RUNFormula := (run_sentence_sem _ _ _).mpr standard_run
  have h:=literal_all_error_reversals stdCanonical std_satisfies_V0 n s
  exact ⟨h.1.mpr hR,h.2.1.mpr hR,h.2.2.1.mpr hR,hR,h.2.2.2.mp hR⟩

#print axioms literal_all_error_reversals
#print axioms std_row_pack
#print axioms standard_run
#print axioms standard_literal_error_truth
end
end PaperI.RelDFA
