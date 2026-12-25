import PaperIIPCMRemaining1055
import PaperIIProducerBasic
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
namespace ATG.PaperII.PCMRecordFields
open PaperI.Native PCMKernelClosure ConePack

/-- Actual fixed-arity literal records. Marked nested pair parsing is
checked by re-encoding, not by treating default empty projections as
successful parsing. This is the front-end for conflict certificates
(arity 8), supplied trace certificates (arity 4), and event records
(arity 1 or 2). No claim of dynamic list-length or local row validation
is made by a fixed-arity checker alone. -/
def field (w : Word) : Word := left (strip w)
def tail (w : Word) : Word := right (strip w)
def pairOK (w : Word) : Bool := mark (pairRaw (field w) (tail w))==w

theorem field_rep : WRep field := PCMWordCompFull.wordComp left strip PCMLeft.left_rep PCMStrip.strip_rep
theorem tail_rep : WRep tail := PCMWordCompFull.wordComp right strip PCMRight.right_rep PCMStrip.strip_rep

theorem pairOK_rep : BRep pairOK := by
  have hP:=PCMPairFull.pair field tail field_rep tail_rep
  have hM:=PCMWordCompFull.wordComp _ _ PCMMarker.marker_rep hP
  have hE:=PCMPairFull.pair _ id hM PCMIdentity.identity_rep
  have h:=PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep hE
  simpa [pairOK,eqPair,left_pair,right_pair] using h

theorem field_pairEncode (a b : Word) : field (RawParser.pairEncode a b)=a := by
  have h:RawParser.pairEncode a b=mark (pairRaw a b):=(mark_pairRaw _ _).symm
  rw [h]
  simp [field,strip,unmark_mark,left_pair]

theorem tail_pairEncode (a b : Word) : tail (RawParser.pairEncode a b)=b := by
  have h:RawParser.pairEncode a b=mark (pairRaw a b):=(mark_pairRaw _ _).symm
  rw [h]
  simp [tail,strip,unmark_mark,right_pair]

theorem pairOK_exact (w : Word) : pairOK w=true ↔
    RawParser.readPair w=some (field w,tail w) := by
  constructor
  · intro h
    have he:RawParser.pairEncode (field w) (tail w)=w:=(mark_pairRaw _ _).symm.trans (beq_iff_eq.mp h)
    conv_lhs=>rw [←he]
    exact RawParser.readPair_complete _ _
  · intro h
    have he:=RawParser.readPair_sound h
    exact beq_iff_eq.mpr ((mark_pairRaw _ _).trans he)

def arity : Nat→Word→Bool
  | 0,w=>w==[true]
  | n+1,w=>pairOK w && arity n (tail w)

theorem arity_rep (n : Nat) : BRep (arity n) := by
  induction n with
  | zero=>
    have hP:=PCMPairFull.pair id (fun _=>[true]) PCMIdentity.identity_rep (ProducerBasic.const_rep [true])
    have hb:=PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep hP
    simpa [arity,eqPair,left_pair,right_pair] using hb
  | succ n ih=>
    have h:=PCMBooleanComp.boolComp (arity n) tail ih tail_rep
    exact PCMConjunctionFull.conjunction _ _ pairOK_rep h

theorem arity_exact (n : Nat) (w : Word) : arity n w=true↔
    ∃ ls:List Word,ls.length=n ∧ encode ls=w := by
  induction n generalizing w with
  | zero=>
    constructor
    · intro h
      exact ⟨[],rfl,(beq_iff_eq.mp h).symm⟩
    · rintro ⟨ls,hl,he⟩
      have h:ls=[]:=List.length_eq_zero_iff.mp hl
      subst ls
      subst w
      rfl
  | succ n ih=>
    constructor
    · intro h
      obtain ⟨hp,ht⟩:=Bool.and_eq_true_iff.mp h
      obtain ⟨ls,hl,he⟩:=(ih (tail w)).mp ht
      have hpair:=RawParser.readPair_sound ((pairOK_exact _).mp hp)
      exact ⟨field w::ls,by simp [hl],by rw [encode,he,hpair]⟩
    · rintro ⟨ls,hl,he⟩
      cases ls with
      | nil=>simp at hl
      | cons a ls=>
        rw [←he,arity,encode,tail_pairEncode]
        have hp:pairOK (RawParser.pairEncode a (encode ls))=true:=by
          apply (pairOK_exact _).mpr
          rw [field_pairEncode,tail_pairEncode]
          exact RawParser.readPair_complete _ _
        have htail:arity n (encode ls)=true:=(ih _).mpr ⟨ls,by simpa using hl,rfl⟩
        simp [hp,htail]

theorem arity_decode (n : Nat) (w : Word) : arity n w=true↔
    ∃ ls:List Word,ls.length=n ∧ decode w=some ls := by
  rw [arity_exact]
  constructor
  · rintro ⟨ls,hl,rfl⟩
    exact ⟨ls,hl,decode_complete _⟩
  · rintro ⟨ls,hl,h⟩
    exact ⟨ls,hl,decode_sound _ _ h⟩

def nth : Nat→Word→Word
  | 0,w=>field w
  | n+1,w=>nth n (tail w)

theorem nth_rep (n : Nat) : WRep (nth n) := by
  induction n with
  | zero=>exact field_rep
  | succ n ih=>exact PCMWordCompFull.wordComp (nth n) tail ih tail_rep

theorem nth_encode (ls : List Word) (n : Nat) (hn:n<ls.length) :
    nth n (encode ls)=ls[n] := by
  induction n generalizing ls with
  | zero=>
    cases ls with
    | nil=>simp at hn
    | cons a ls=>exact field_pairEncode _ _
  | succ n ih=>
    cases ls with
    | nil=>simp at hn
    | cons a ls=>
      simp only [nth,encode,tail_pairEncode,List.getElem_cons_succ]
      exact ih ls (by simp at hn;omega)

#print axioms pairOK_rep
#print axioms arity_rep
#print axioms arity_decode
#print axioms nth_rep
#print axioms nth_encode
end ATG.PaperII.PCMRecordFields
