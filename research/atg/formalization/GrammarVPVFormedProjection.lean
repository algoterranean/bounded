import GrammarVPVFormedValid

/-! Intrinsic finite CN formation of actual terminal/binary relation
arrays directly from physical marked grammar records. -/
namespace ATG.GrammarVPVFormedProjection
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVFormation ATG.GrammarVPVLanguage ATG.GrammarVPVFormedPower
open ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVFormedCYK ATG.GrammarVPVFormedRow
open ATG.GrammarVPVFormedValid ATG.GrammarRecords ATG.GrammarWholeFormula
open ATG.GrammarPhysicalRows ATG.GrammarListCheck ATG.GrammarArbitraryCYK
open ATG.GrammarProjection ATG.GrammarRecordCheck ATG.GrammarField
open ATG.GrammarCYK ATG.MonotoneTV0 ATG.NonstandardStrings
noncomputable section
set_option maxHeartbeats 2000000

def pStart {k : Nat} {ctx : Fin k→Ty} (q w r : CTerm k ctx Ty.num) :=
  cplus (cplus q twoT) (cmul r (cplus (cmul threeT w) twoT))
def pOffset {k : Nat} {ctx : Fin k→Ty} (q w r f : CTerm k ctx Ty.num) :=
  cplus (cplus (pStart q w r) oT) (cmul f w)
def pField {k : Nat} {ctx : Fin k→Ty} (q w r f : CTerm k ctx Ty.num) (G : CTerm k ctx Ty.str) :=
  fieldT w (pOffset q w r f) q G

abbrev PCtx := prepend RowArg
abbrev TACtx := prepend PCtx
abbrev TTCtx := prepend TACtx
abbrev TRCtx := prepend TTCtx

-- TRCtx = r,t,a,z,q,w,m,e,G.
def terminalPred : BFormula TRCtx :=
  .and (bEq (.var 3) (pair (.var 2) (.var 1)))
    (.and (.neg (bBit (pStart (.var 4) (.var 5) (.var 0)) (.var 8)))
      (.and (bEq (pField (.var 4) (.var 5) (.var 0) zT (.var 8)) (.var 2))
        (biff (bBit (pOffset (.var 4) (.var 5) (.var 0) threeT) (.var 8))
          (bEq (.var 1) oT))))

def terminalFormula : BFormula PCtx :=
  .ex (.sizeVar 1) (.ex (.add .one .one) (.ex (.sizeVar 5) terminalPred))

def terminalCode : Code 5 RowArg Ty.str :=
  bcomp terminalFormula (.add (pairBase (.sizeVar 0) .one) .one)

abbrev BACtx := prepend PCtx
abbrev BBCtx := prepend BACtx
abbrev BCCtx := prepend BBCtx
abbrev BRCtx := prepend BCCtx

-- BRCtx = r,c,b,a,z,q,w,m,e,G.
def binaryPred : BFormula BRCtx :=
  .and (bEq (.var 4) (idxT (.var 3) (.var 2) (.var 1)))
    (.and (bBit (pStart (.var 5) (.var 6) (.var 0)) (.var 9))
      (.and (bEq (pField (.var 5) (.var 6) (.var 0) zT (.var 9)) (.var 3))
        (.and (bEq (pField (.var 5) (.var 6) (.var 0) oT (.var 9)) (.var 2))
          (bEq (pField (.var 5) (.var 6) (.var 0) twoT (.var 9)) (.var 1)))))

def binaryFormula : BFormula PCtx :=
  .ex (.sizeVar 1) (.ex (.sizeVar 2) (.ex (.sizeVar 3) (.ex (.sizeVar 6) binaryPred)))

def binaryCode : Code 5 RowArg Ty.str :=
  bcomp binaryFormula (.add (pairBase (pairBase (.sizeVar 0) (.sizeVar 0)) (.sizeVar 0)) .one)

def terminalArray (q w m e : Nat) (G : Str) : Str :=
  (realizeCode terminalCode).run (rowArgs q w m e G)
def binaryArray (q w m e : Nat) (G : Str) : Str :=
  (realizeCode binaryCode).run (rowArgs q w m e G)

def satField (G : Str) (q w r f : Nat) :=
  (ATG.GrammarVPVFormedField.read (offset q w r f) q G w).val.length

def TMatch (G : Str) (q w r a : Nat) (t : Bool) : Prop :=
  ¬rawBit (start q w r) G.val ∧ fieldValue G q w r 0=a ∧
    G.val[start q w r+1+3*w]?.getD false=t

def BMatch (G : Str) (q w r a b c : Nat) : Prop :=
  rawBit (start q w r) G.val ∧ fieldValue G q w r 0=a ∧
    fieldValue G q w r 1=b ∧ fieldValue G q w r 2=c

theorem satField_eq {G : Str} {q w m e r f a : Nat} (h : HeaderLocal q w m e G.val)
    (hr : r<m) (hf : f<3) (ha : a<q) :
    satField G q w r f=a ↔ fieldValue G q w r f=a := by
  unfold satField fieldValue
  rw [ATG.GrammarVPVFormedField.read_correct _ _ _ _ (row_offsets h hr hf)]
  omega

theorem terminalArray_raw (q w m e : Nat) (G : Str) (z : Nat) :
    rawBit z (terminalArray q w m e G).val ↔
      z < pairN q 1+1 ∧ ∃ a<q,∃ t<2,∃ r<m,z=pairN a t ∧
        ¬rawBit (start q w r) G.val ∧ satField G q w r 0=a ∧
          (rawBit (start q w r+1+3*w) G.val↔t=1) := by
  unfold terminalArray terminalCode
  rw [bcomp_bit]
  simp only [terminalFormula,bsat,terminalPred,bEq_sat,bBit_sat,biff_sat,fieldT_value,pField]
  rw [show ((Base.add (pairBase (.sizeVar 0) .one) .one).op.run (rowArgs q w m e G) : Nat)=pairN q 1+1 from rfl]
  rfl

theorem binaryArray_raw (q w m e : Nat) (G : Str) (z : Nat) :
    rawBit z (binaryArray q w m e G).val ↔
      z < idx q q q+1 ∧ ∃ a<q,∃ b<q,∃ c<q,∃ r<m,z=idx a b c ∧
        rawBit (start q w r) G.val ∧ satField G q w r 0=a ∧
          satField G q w r 1=b ∧ satField G q w r 2=c := by
  unfold binaryArray binaryCode
  rw [bcomp_bit]
  simp only [binaryFormula,bsat,binaryPred,bEq_sat,bBit_sat,fieldT_value,pField]
  rw [show ((Base.add (pairBase (pairBase (.sizeVar 0) (.sizeVar 0)) (.sizeVar 0)) .one).op.run (rowArgs q w m e G) : Nat)=idx q q q+1 from rfl]
  rfl

theorem terminalArray_match {G : Str} {q w m e a : Nat} (h : HeaderLocal q w m e G.val)
    (ha : a<q) (t : Bool) :
    terminalBit (terminalArray q w m e G).val a t ↔ ∃ r<m,TMatch G q w r a t := by
  unfold terminalBit
  rw [terminalArray_raw]
  have hbound : pairN a (if t then 1 else 0) < pairN q 1+1 := by
    have hp:=pair_monotone (Nat.le_of_lt ha) (show (if t then 1 else 0)≤1 by cases t <;> decide)
    omega
  constructor
  · rintro ⟨_,a',ha',u,hu,r,hr,hp,htag,hfield,hend⟩
    obtain ⟨rfl,rfl⟩:=pair_injective hp
    refine ⟨r,hr,htag,(satField_eq h hr (by decide) ha).mp hfield,?_⟩
    cases t <;> cases he : G.val[start q w r+1+3*w]?.getD false <;>
      simp_all [rawBit]
  · rintro ⟨r,hr,htag,hfield,hend⟩
    refine ⟨hbound,a,ha,if t then 1 else 0,by cases t <;> decide,r,hr,rfl,htag,
      (satField_eq h hr (by decide) ha).mpr hfield,?_⟩
    cases t <;> simp_all [rawBit]

theorem binaryArray_match {G : Str} {q w m e a b c : Nat} (h : HeaderLocal q w m e G.val)
    (ha : a<q) (hb : b<q) (hc : c<q) :
    binaryBit (binaryArray q w m e G).val a b c ↔ ∃ r<m,BMatch G q w r a b c := by
  unfold binaryBit
  rw [binaryArray_raw]
  have hbound : idx a b c < idx q q q+1 := by
    have hp:=pair_monotone (pair_monotone (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (Nat.le_of_lt hc)
    unfold idx
    omega
  constructor
  · rintro ⟨_,a',ha',b',hb',c',hc',r,hr,hi,htag,hA,hB,hC⟩
    obtain ⟨hp,rfl⟩:=pair_injective hi
    obtain ⟨rfl,rfl⟩:=pair_injective hp
    exact ⟨r,hr,htag,(satField_eq h hr (by decide) ha).mp hA,
      (satField_eq h hr (by decide) hb).mp hB,(satField_eq h hr (by decide) hc).mp hC⟩
  · rintro ⟨r,hr,htag,hA,hB,hC⟩
    exact ⟨hbound,a,ha,b,hb,c,hc,r,hr,rfl,htag,(satField_eq h hr (by decide) ha).mpr hA,
      (satField_eq h hr (by decide) hb).mpr hB,(satField_eq h hr (by decide) hc).mpr hC⟩

theorem terminalMatch_decode {G : Str} {q m e r a : Nat} {t : Bool}
    (_h : HeaderLocal q (width q) m e G.val) (_hr : r<m) (R : Rule)
    (hd : decodeRule q (physical G.val q (width q) r)=some R) :
    TMatch G q (width q) r a t ↔ R=.terminal a t := by
  let w:=width q
  let W:=physical G.val q w r
  have hp : pval W 1 w=fieldValue G q w r 0 := by
    simpa [W,fieldValue] using physical_value G.val q w r 0 (by decide)
  have ht : rawBit 0 W ↔ rawBit (start q w r) G.val := by
    unfold W physical
    simpa using slice_bit G.val (start q w r) (stride w) 0 (by unfold stride;omega)
  have he : W[1+3*w]?.getD false=G.val[start q w r+1+3*w]?.getD false := by
    unfold W physical
    simpa [Nat.add_assoc] using slice_digit G.val (start q w r) (stride w) (1+3*w) (by unfold stride;omega)
  unfold TMatch
  rw [← hp,← ht,← he]
  have hh:=(decodeRule_certificate _ _ _).mp hd
  cases R with
  | terminal a' t'=>
    obtain ⟨_,htag,hA,hfa,hfb,hfc,hend⟩:=hh
    rw [(fieldCertificate_correct _ _ _ _ _).mp hfa |>.2.1,hend]
    have htag' : ¬rawBit 0 W := htag
    simp [htag']
  | binary a' b c=>
    obtain ⟨_,htag,_,_,_,_,_,_,_⟩:=hh
    have htag' : rawBit 0 W := htag
    simp [htag']

theorem binaryMatch_decode {G : Str} {q m e r a b c : Nat}
    (_h : HeaderLocal q (width q) m e G.val) (_hr : r<m) (R : Rule)
    (hd : decodeRule q (physical G.val q (width q) r)=some R) :
    BMatch G q (width q) r a b c ↔ R=.binary a b c := by
  let w:=width q
  let W:=physical G.val q w r
  have hA : pval W 1 w=fieldValue G q w r 0 := by
    simpa [W,fieldValue] using physical_value G.val q w r 0 (by decide)
  have hB : pval W (1+w) w=fieldValue G q w r 1 := by
    simpa [W,fieldValue] using physical_value G.val q w r 1 (by decide)
  have hC : pval W (1+2*w) w=fieldValue G q w r 2 :=
    physical_value G.val q w r 2 (by decide)
  have ht : rawBit 0 W ↔ rawBit (start q w r) G.val := by
    unfold W physical
    simpa using slice_bit G.val (start q w r) (stride w) 0 (by unfold stride;omega)
  unfold BMatch
  rw [← ht,← hA,← hB,← hC]
  have hh:=(decodeRule_certificate _ _ _).mp hd
  cases R with
  | terminal a' t=>
    obtain ⟨_,htag,_,_,_,_,_⟩:=hh
    have htag' : ¬rawBit 0 W := htag
    simp [htag']
  | binary a' b' c'=>
    obtain ⟨_,htag,_,_,_,hfa,hfb,hfc,_⟩:=hh
    rw [(fieldCertificate_correct _ _ _ _ _).mp hfa |>.2.1,
      (fieldCertificate_correct _ _ _ _ _).mp hfb |>.2.1,
      (fieldCertificate_correct _ _ _ _ _).mp hfc |>.2.1]
    have htag' : rawBit 0 W := htag
    simp [htag']

theorem formedRuleRelation {G : Str} {q m e : Nat} {rs : List Rule}
    (h : HeaderLocal q (width q) m e G.val)
    (hrows : ∀ r<m,∃ R,decodeRule q (physical G.val q (width q) r)=some R)
    (hd : decodeGrammar G.val=some (q,decide (e=1),rs)) :
    RuleRelation q rs (terminalArray q (width q) m e G).val
      (binaryArray q (width q) m e G).val := by
  constructor
  · intro a ha t
    rw [terminalArray_match h ha t,decoded_index_iff h hd]
    constructor
    · rintro ⟨r,hr,hm⟩
      obtain ⟨R,hR⟩:=hrows r hr
      rw [(terminalMatch_decode h hr R hR).mp hm] at hR
      exact ⟨r,hr,hR⟩
    · rintro ⟨r,hr,hR⟩
      exact ⟨r,hr,(terminalMatch_decode h hr _ hR).mpr rfl⟩
  · intro a ha b hb c hc
    rw [binaryArray_match h ha hb hc,decoded_index_iff h hd]
    constructor
    · rintro ⟨r,hr,hm⟩
      obtain ⟨R,hR⟩:=hrows r hr
      rw [(binaryMatch_decode h hr R hR).mp hm] at hR
      exact ⟨r,hr,hR⟩
    · rintro ⟨r,hr,hR⟩
      exact ⟨r,hr,(binaryMatch_decode h hr _ hR).mpr rfl⟩

#print axioms satField_eq
#print axioms terminalArray_raw
#print axioms binaryArray_raw
#print axioms terminalArray_match
#print axioms binaryArray_match
#print axioms terminalMatch_decode
#print axioms binaryMatch_decode
#print axioms formedRuleRelation
end
end ATG.GrammarVPVFormedProjection
