import PaperIIPCMRecordCompare
import PaperIIPCMRecordLocal

set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMRecordCodeRow
open PaperI.Native PCMKernelClosure PCMRecordCompare PCMRecordLocal PCMRecordFields ConePack

/-- Native lex comparison agrees with actual big-endian values only under
the explicit equal-width check. No exponentially large unary decoding of
an arbitrary malicious binary field is performed. -/
theorem lex_value_equal_width (A B:Word) (h:A.length=B.length) :
    lexLE A B=decide (beValue A≤beValue B) := by
  induction A generalizing B with
  | nil=>
    have hB:B=[]:=List.length_eq_zero_iff.mp (by simpa using h.symm)
    subst B
    rfl
  | cons a A ih=>
    cases B with
    | nil=>simp at h
    | cons b B=>
      have hh:A.length=B.length:=by simpa using h
      have hA:=beValue_bound A
      have hB:=beValue_bound B
      rw [hh] at hA
      cases a <;> cases b
      · simpa [lexLE,beValue,bitNat] using ih B hh
      · simp [lexLE,beValue,bitNat,hh]
        omega
      · simp [lexLE,beValue,bitNat,hh]
        omega
      · simpa [lexLE,beValue,bitNat,hh] using ih B hh

def boundedBinary (w:Word):Bool:=lengthEq w && lexPair w

theorem boundedBinary_rep : BRep boundedBinary :=
  PCMConjunctionFull.conjunction _ _ lengthEq_rep lex_rep

theorem boundedBinary_exact (a b:Word) :
    boundedBinary (pairRaw a b)=true ↔ a.length=b.length ∧ beValue a≤beValue b := by
  unfold boundedBinary lengthEq lexPair
  rw [left_pair,right_pair]
  by_cases h:a.length=b.length
  · simp [h,lex_value_equal_width a b h]
  · simp [h]

theorem arity_encode_exact (n:Nat) (L:List Word) :
    arity n (encode L)=true ↔ L.length=n := by
  rw [arity_decode,decode_complete]
  simp

theorem tritShape_value (w:Word) :
    tritShape w=true ↔ w.length=2 ∧ beValue w<3 := by
  rw [tritShape_exact]
  unfold decodeTrit
  by_cases h:w.length=2 <;> by_cases h':beValue w<3 <;> simp [h,h']

/-- The kth action code is checked in its literal two-bit field, not
merely presumed in range after parsing. Fixed arity depends only on kind. -/
def checkActionFields : Nat→Word→Bool
  | 0,_=>true
  | n+1,w=>checkActionFields n w && tritShape (nth (n+1) w)

theorem checkActionFields_rep (n:Nat) : BRep (checkActionFields n) := by
  induction n with
  | zero=>
    have h:=eqConst_rep ([]:Word)
    have hc:=PCMBooleanComp.boolComp _ (fun _=>[]) h (ProducerBasic.const_rep [])
    simpa [checkActionFields,eqConst] using hc
  | succ n ih=>
    exact PCMConjunctionFull.conjunction _ _ ih
      (PCMBooleanComp.boolComp _ _ tritShape_rep (nth_rep (n+1)))

theorem checkActionFields_exact (n:Nat) (dest:Word) (L:List Word) (h:n≤L.length) :
    checkActionFields n (encode (dest::L))=true ↔
    ∀ i (hi:i<n),(L[i]'(by omega)).length=2 ∧ beValue (L[i]'(by omega))<3 := by
  induction n with
  | zero=>simp [checkActionFields]
  | succ n ih=>
    rw [checkActionFields,Bool.and_eq_true,ih (by omega),
      nth_encode _ _ (by simp;omega),List.getElem_cons_succ,tritShape_value]
    constructor
    · rintro ⟨hL,hl⟩ i hi
      by_cases he:i=n
      · subst i;exact hl
      · exact hL i (by omega)
    · intro hL
      exact ⟨fun i hi=>hL i (by omega),hL n (by omega)⟩

def rowDestInput (w:Word):Word := pairRaw (nth 0 (right w)) (left w)

theorem rowDestInput_rep : WRep rowDestInput :=
  PCMPairFull.pair _ _
    (PCMWordCompFull.wordComp _ _ (nth_rep 0) PCMRight.right_rep) PCMLeft.left_rep

/-- Actual one-row supplied record validator. Input is the raw pair of the
supplied rank-(q+1) binary cap and the length-delimited ordered list
[dest, action₀,…]. The checker does not trust a decoded Nat or width. -/
def codeRowCheck (k:Kind) (w:Word):Bool :=
  arity (fields k+1) (right w) &&
    boundedBinary (rowDestInput w) && checkActionFields (fields k) (right w)

theorem codeRowCheck_rep (k:Kind) : BRep (codeRowCheck k) := by
  have ha:=PCMBooleanComp.boolComp _ _ (arity_rep (fields k+1)) PCMRight.right_rep
  have hb:=PCMBooleanComp.boolComp _ _ boundedBinary_rep rowDestInput_rep
  have hc:=PCMBooleanComp.boolComp _ _ (checkActionFields_rep (fields k)) PCMRight.right_rep
  exact PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ ha hb) hc

theorem codeRowCheck_exact (k:Kind) (q b:Nat) (dest:Word) (L:List Word)
    (hcap:q+1<2^b) :
    codeRowCheck k (pairRaw (beBits b (q+1)) (encode (dest::L)))=true ↔
      dest.length=b ∧ L.length=fields k ∧ (∀ a∈L,a.length=2) ∧
        rowOK k q ⟨beValue dest,L.map beValue⟩=true := by
  unfold codeRowCheck rowDestInput
  rw [left_pair,right_pair,nth_encode _ _ (by simp),List.getElem_cons_zero,
    Bool.and_eq_true,Bool.and_eq_true,arity_encode_exact,boundedBinary_exact,beBits_length,
    beBits_value b (q+1) hcap]
  constructor
  · rintro ⟨⟨hlen,hd,hv⟩,ha⟩
    have hL:L.length=fields k:=by simp at hlen;omega
    have ha':= (checkActionFields_exact (fields k) dest L (by omega)).mp ha
    refine ⟨hd,hL,?_,(rowOK_iff _ _ _).mpr ⟨hv,by simp [hL],?_⟩⟩
    · intro a haa
      obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp haa
      exact (congrArg List.length he).symm.trans (ha' i (by omega)).1
    · intro a haa
      obtain ⟨w,hw,rfl⟩:=List.mem_map.mp haa
      obtain ⟨i,hi,he⟩:=List.mem_iff_getElem.mp hw
      exact (congrArg beValue he) ▸ (ha' i (by omega)).2
  · rintro ⟨hd,hL,hwidth,hgood⟩
    obtain ⟨hv,_,hval⟩:=(rowOK_iff _ _ _).mp hgood
    refine ⟨⟨by simp [hL],hd,hv⟩,(checkActionFields_exact (fields k) dest L (by omega)).mpr ?_⟩
    intro i hi
    have hm:L[i]'(by omega)∈L:=List.getElem_mem _
    exact ⟨hwidth _ hm,hval _ (List.mem_map_of_mem hm)⟩

/-- The literal native width is fixed by the rank rows, so this directly
checks genuine rows against the actual rank-(q+1) binary field. -/
theorem codeRowCheck_native_rank (k:Kind) (q:Nat) (dest:Word) (L:List Word) :
    codeRowCheck k (pairRaw (beBits (width q) (q+1)) (encode (dest::L)))=true ↔
      dest.length=width q ∧ L.length=fields k ∧ (∀ a∈L,a.length=2) ∧
        rowOK k q ⟨beValue dest,L.map beValue⟩=true :=
  codeRowCheck_exact k q _ dest L (width_bound q)

end ATG.PaperII.PCMRecordCodeRow

#print axioms ATG.PaperII.PCMRecordCodeRow.lex_value_equal_width
#print axioms ATG.PaperII.PCMRecordCodeRow.boundedBinary_rep
#print axioms ATG.PaperII.PCMRecordCodeRow.boundedBinary_exact
#print axioms ATG.PaperII.PCMRecordCodeRow.arity_encode_exact
#print axioms ATG.PaperII.PCMRecordCodeRow.tritShape_value
#print axioms ATG.PaperII.PCMRecordCodeRow.checkActionFields_rep
#print axioms ATG.PaperII.PCMRecordCodeRow.checkActionFields_exact
#print axioms ATG.PaperII.PCMRecordCodeRow.rowDestInput_rep
#print axioms ATG.PaperII.PCMRecordCodeRow.codeRowCheck_rep
#print axioms ATG.PaperII.PCMRecordCodeRow.codeRowCheck_exact
#print axioms ATG.PaperII.PCMRecordCodeRow.codeRowCheck_native_rank
