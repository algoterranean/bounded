import PaperINativeFormula
import PaperIIITrace

namespace ATGPaperIIIModSyntax
open ATG.TwoSorted
open PaperI.NativeFormula

/-- Input X is marked, but its marker at x is not data: the requested r
    cells are all below x. Output is a one-hot rectangle plus marker. -/
def addr (m : Nat) (i z : E) : E := add (mul i (numeral m)) z

def nextRel (m : Nat) (i a b : E) : P :=
  let oneStep := or (and (lt (succ a) (numeral m)) (eq b (succ a)))
      (and (eq (succ a) (numeral m)) (eq b zero))
  and (imp (bit i 0) oneStep) (imp (not (bit i 0)) (eq b a))

/-- Free numeric r=0, free strings X=0, Z=1. No extra function symbol:
    m is an actual fixed finite numeral, not a modular counting primitive. -/
def modFormula (m : Nat) : Formula :=
  let r := free 0
  let area := mul (succ r) (numeral m)
  (and (eq (len 1) (succ area)) (and (bit area 1)
    (and (bit (addr m zero zero) 1)
      (and
        (all r fun i =>
          existsN (numeral m) fun a => and (lt a (numeral m))
            (all (numeral m) fun z => imp (lt z (numeral m))
              (iff (bit (addr m i z) 1) (eq a z))))
        (all r fun i => imp (lt i r)
          (all (numeral m) fun a => imp (lt a (numeral m))
            (all (numeral m) fun b => imp (lt b (numeral m))
              (imp (and (bit (addr m i a) 1) (bit (addr m (succ i) b) 1))
                (nextRel m i a b))))))))) 0

def ModLocal (m r : Nat) (X Z : List Bool) : Prop :=
  Z.length=(r+1)*m+1 ∧ bitAt Z ((r+1)*m) ∧ bitAt Z 0 ∧
  (∀ i≤r, ∃ a<m, ∀ z<m, bitAt Z (i*m+z) ↔ a=z) ∧
  (∀ i<r, ∀ a<m, ∀ b<m, bitAt Z (i*m+a) → bitAt Z ((i+1)*m+b) →
    b=(a+ATGPaperIIITrace.bitNat (X.getD i false))%m)

theorem nextRel_arith (m a b : Nat) (x : Bool) (_hm : 0<m) (ha : a<m) :
    ((x=true → (a+1<m ∧ b=a+1) ∨ (a+1=m ∧ b=0)) ∧
      (¬x=true → b=a)) ↔ b=(a+ATGPaperIIITrace.bitNat x)%m := by
  cases x
  · simp [ATGPaperIIITrace.bitNat,Nat.mod_eq_of_lt ha]
  · simp [ATGPaperIIITrace.bitNat]
    by_cases h : a+1<m
    · simp [h,Nat.mod_eq_of_lt h,show a+1≠m by omega]
    · have h' : a+1=m := by omega
      simp [h']

/-- Direct evaluation of literal bounded old-language syntax. -/
theorem modFormula_semantics (m r : Nat) (X Z : List Bool) (hm : 0<m) :
    Eval listModel (fun _=>r) (fun i=>if i=0 then X else Z) (modFormula m) ↔ ModLocal m r X Z := by
  simp [modFormula,addr,nextRel,ModLocal,listModel,bitAt,Eval,evalTerm,push,
    all,existsN,free,len,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,imp,PaperI.NativeFormula.not,iff,add,mul,zero,one,succ,numeral,
    eval_natTerm_expanded,Nat.lt_iff_le_and_ne,and_imp]
  intro _ _ _
  constructor
  · rintro ⟨hrow,hstep⟩
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨a,ha,hane,hz⟩ := hrow i hi
      exact ⟨a,hane,fun z hz' hn=>⟨(hz z hz' hn).1,(hz z hz' hn).2⟩⟩
    · intro i hi hine a ha hane b hb hbne h1 h2
      have H := hstep i hi hine a ha hane b hb hbne h1 h2
      apply (nextRel_arith m a b (X.getD i false) hm (by omega)).mp
      simpa [Nat.lt_iff_le_and_ne] using H
  · rintro ⟨hrow,hstep⟩
    refine ⟨?_,?_⟩
    · intro i hi
      obtain ⟨a,⟨ha,hane⟩,hz⟩ := hrow i hi
      exact ⟨a,ha,⟨ha,hane⟩,fun z hz' hn=>⟨(hz z hz' hn).mp,(hz z hz' hn).mpr⟩⟩
    · intro i hi hine a ha hane b hb hbne h1 h2
      have H := hstep i hi hine a ha hane b hb hbne h1 h2
      simpa [Nat.lt_iff_le_and_ne] using (nextRel_arith m a b (X.getD i false) hm (by omega)).mpr H

/-- Read and pack supplied residue rows, without recomputing the count. -/
def inputBits (X : List Bool) (r : Nat) : Fin r→Bool :=
  fun i=>X.getD i.val false

def rowData {m r : Nat} {X : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) : List Bool :=
  (List.range ((r+1)*m)).map fun k=>
    if h : k/m<r+1 then decide ((P.row ⟨k/m,h⟩).val=k%m) else false

def rowWord {m r : Nat} {X : List Bool} (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) : List Bool :=
  PaperI.Native.mark (rowData P)

theorem rowWord_shape {m r : Nat} {X : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) :
    (rowWord P).length=(r+1)*m+1 := by simp [rowWord,rowData,PaperI.Native.mark]

theorem rowWord_bit {m r : Nat} {X : List Bool} (P : ATGPaperIIITrace.Prefix m r (inputBits X r))
    (hm : 0<m) (i : Fin (r+1)) (z : Nat) (hz : z<m) :
    bitAt (rowWord P) (i.val*m+z) ↔ (P.row i).val=z := by
  have hbound : i.val*m+z<(r+1)*m := by
    have h1 := Nat.mul_le_mul_right m (show i.val+1≤r+1 by omega)
    rw [Nat.add_mul,Nat.one_mul] at h1
    omega
  have hdiv : (i.val*m+z)/m=i.val := by
    rw [Nat.mul_comm i.val m,Nat.mul_add_div hm,Nat.div_eq_of_lt hz,Nat.add_zero]
  have hmod : (i.val*m+z)%m=z := by
    rw [Nat.mul_comm i.val m,Nat.mul_add_mod,Nat.mod_eq_of_lt hz]
  unfold bitAt rowWord
  rw [mark_getD_data (by simpa [rowData] using hbound)]
  simp only [rowData,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hbound,
    Option.map_some,Option.getD_some,hdiv,hmod,dif_pos i.isLt,decide_eq_true_eq]

theorem rowWord_marker {m r : Nat} {X : List Bool} (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) :
    bitAt (rowWord P) ((r+1)*m) := by
  have h : (rowData P).length=(r+1)*m := by simp [rowData]
  rw [← h]
  unfold bitAt rowWord PaperI.Native.mark
  simp [List.getD_eq_getElem?_getD]

theorem rowWord_good {m r : Nat} {X : List Bool} (P : ATGPaperIIITrace.Prefix m r (inputBits X r))
    (hm : 0<m) : ModLocal m r X (rowWord P) := by
  refine ⟨rowWord_shape P,rowWord_marker P,?_,?_,?_⟩
  · have H := (rowWord_bit P hm ⟨0,by omega⟩ 0 hm).mpr P.init
    simpa using H
  · intro i hi
    let j : Fin (r+1) := ⟨i,by omega⟩
    exact ⟨(P.row j).val,(P.row j).isLt,fun z hz=>rowWord_bit P hm j z hz⟩
  · intro i hi a ha b hb h1 h2
    let j : Fin r := ⟨i,hi⟩
    have hA := (rowWord_bit P hm j.castSucc a ha).mp h1
    have hB := (rowWord_bit P hm j.succ b hb).mp h2
    have hu := P.update j
    simpa [hA,hB,inputBits] using hu

theorem modLocal_prefix_exact {m r : Nat} {X Z : List Bool} (H : ModLocal m r X Z) :
    ∃ P : ATGPaperIIITrace.Prefix m r (inputBits X r),
      ∀ j : Fin (r+1),∀ z<m,bitAt Z (j.val*m+z) ↔ (P.row j).val=z := by
  classical
  let v : Fin (r+1)→Nat := fun j=>Classical.choose (H.2.2.2.1 j.val (by omega))
  have hv : ∀ j, v j<m ∧ ∀ z<m, bitAt Z (j.val*m+z) ↔ v j=z :=
    fun j=>Classical.choose_spec (H.2.2.2.1 j.val (by omega))
  have h0 : 0<m := by have := (hv ⟨0,by omega⟩).1; omega
  refine ⟨⟨fun j=>⟨v j,(hv j).1⟩,?_,?_⟩,?_⟩
  · exact ((hv ⟨0,by omega⟩).2 0 h0).mp (by simpa using H.2.2.1)
  · intro i
    have ha := (hv i.castSucc).1
    have hb := (hv i.succ).1
    exact H.2.2.2.2 i.val i.isLt _ ha _ hb
      (((hv i.castSucc).2 _ ha).mpr rfl) (((hv i.succ).2 _ hb).mpr rfl)

  · intro j z hz; exact (hv j).2 z hz

theorem modLocal_prefix {m r : Nat} {X Z : List Bool} (H : ModLocal m r X Z) :
    Nonempty (ATGPaperIIITrace.Prefix m r (inputBits X r)) := by
  obtain ⟨P,_⟩ := modLocal_prefix_exact H
  exact ⟨P⟩

theorem modFormula_prefix {m r : Nat} {X Z : List Bool} (hm : 0<m)
    (H : Eval listModel (fun _=>r) (fun i=>if i=0 then X else Z) (modFormula m)) :
    Nonempty (ATGPaperIIITrace.Prefix m r (inputBits X r)) :=
  modLocal_prefix ((modFormula_semantics m r X Z hm).mp H)

theorem prefix_formula {m r : Nat} {X : List Bool} (hm : 0<m)
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) :
    Eval listModel (fun _=>r) (fun i=>if i=0 then X else rowWord P) (modFormula m) :=
  (modFormula_semantics m r X (rowWord P) hm).mpr (rowWord_good P hm)

def carryWord (m r : Nat) (X Z : List Bool) : List Bool :=
  PaperI.Native.mark ((List.range r).map fun j=>X.getD j false && Z.getD (j*m+(m-1)) false)

theorem carryWord_data (m r : Nat) (X Z : List Bool) (i : Fin r) :
    inputBits (carryWord m r X Z) r i=(X.getD i.val false && Z.getD (i.val*m+(m-1)) false) := by
  unfold carryWord inputBits
  rw [mark_getD_data (by simp [i.isLt])]
  simp [List.getD_eq_getElem?_getD]

theorem carryWord_correct {m r : Nat} {X Z : List Bool}
    (P : ATGPaperIIITrace.Prefix m r (inputBits X r)) (hm : 0<m)
    (H : ∀ j : Fin (r+1),∀ z<m,bitAt Z (j.val*m+z) ↔ (P.row j).val=z) :
    inputBits (carryWord m r X Z) r=ATGPaperIIITrace.carry P := by
  funext i
  rw [carryWord_data]
  have ha := (P.row i.castSucc).isLt
  have hz := H i.castSucc (m-1) (by omega)
  have he : Z.getD (i.val*m+(m-1)) false=true ↔ (P.row i.castSucc).val=m-1 := hz
  unfold ATGPaperIIITrace.carry inputBits
  cases hx : X.getD i.val false
  · simp [ATGPaperIIITrace.bitNat,show ¬m≤(P.row i.castSucc).val by omega]
  · simp only [Bool.true_and,ATGPaperIIITrace.bitNat]
    apply Bool.eq_iff_iff.mpr
    rw [he,decide_eq_true_eq]
    change (P.row i.castSucc).val=m-1 ↔ m≤(P.row i.castSucc).val+1
    omega

/-- The literal two-input same-length carry compiler. No high scan is
    synthesized; it is supplied for the exactly specified carry word. -/
theorem literal_combine (m p r : Nat) (hm : 0<m) (hp : 0<p) (X Z V : List Bool)
    (hZ : Eval listModel (fun _=>r) (fun i=>if i=0 then X else Z) (modFormula m))
    (hV : Eval listModel (fun _=>r) (fun i=>if i=0 then carryWord m r X Z else V) (modFormula p)) :
    ∃ W,Eval listModel (fun _=>r) (fun i=>if i=0 then X else W) (modFormula (m*p)) := by
  obtain ⟨P,hP⟩ := modLocal_prefix_exact ((modFormula_semantics m r X Z hm).mp hZ)
  obtain ⟨Q⟩ := modFormula_prefix hp hV
  have he := carryWord_correct P hm hP
  let Q' : ATGPaperIIITrace.Prefix p r (ATGPaperIIITrace.carry P) := he ▸ Q
  let R := ATGPaperIIITrace.combine hm hp P Q'
  exact ⟨rowWord R,prefix_formula (Nat.mul_pos hm hp) R⟩

end ATGPaperIIIModSyntax
#print axioms ATGPaperIIIModSyntax.nextRel_arith
#print axioms ATGPaperIIIModSyntax.modFormula_semantics
#print axioms ATGPaperIIIModSyntax.rowWord_shape
#print axioms ATGPaperIIIModSyntax.rowWord_bit
#print axioms ATGPaperIIIModSyntax.rowWord_marker
#print axioms ATGPaperIIIModSyntax.rowWord_good
#print axioms ATGPaperIIIModSyntax.modLocal_prefix_exact
#print axioms ATGPaperIIIModSyntax.modLocal_prefix
#print axioms ATGPaperIIIModSyntax.modFormula_prefix
#print axioms ATGPaperIIIModSyntax.prefix_formula
#print axioms ATGPaperIIIModSyntax.carryWord_data
#print axioms ATGPaperIIIModSyntax.carryWord_correct
#print axioms ATGPaperIIIModSyntax.literal_combine
