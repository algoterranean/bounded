import PaperIIPCMRecordTransition
import PaperIIPCMIndexFull
set_option maxHeartbeats 2000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMRecordSelection
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordHot PCMRecordCanonical
open PCMRecordCompose PCMRecordTransition PCMIndexFull ConePack

def hotUnary (w:Word):Word:=List.replicate (w.findIdx id) true

def rankAt (w:Word):Word:=lookup (pairRaw (hotUnary (left w)) (right w))

theorem rankAt_rep : WRep rankAt :=
  PCMWordCompFull.wordComp lookup (fun w=>pairRaw (hotUnary (left w)) (right w)) lookup_rep
    (PCMPairFull.pair _ _
      (PCMWordCompFull.wordComp hotUnary left hotIndex_rep PCMLeft.left_rep) PCMRight.right_rep)

theorem rankAt_exact (q i:Nat) (hi:i<q+2):
    rankAt (pairRaw (oneHot (q+2) i) (encode (rankRows q)))=beBits (width q) i := by
  unfold rankAt hotUnary
  rw [left_pair,right_pair,oneHot_findIdx hi,lookup_encoded,List.length_replicate]
  simp [rankRows,List.getElem?_map,List.getElem?_range hi]

/-- Fields in a native selected-rule address record: actual state one-hot,
actual input-symbol unary, one unary field per work symbol, then genuine
table. The symbol values must be obtained from measured fields elsewhere.
This code computes the native base-4/base-3 row number in UNARY by fixed
multiples and appends; no arbitrary binary-number expansion. -/
def stateUnary (w:Word):Word:=hotUnary (nth 0 w)

theorem stateUnary_rep : WRep stateUnary :=
  PCMWordCompFull.wordComp hotUnary (nth 0) hotIndex_rep (nth_rep 0)

def repeatAppend (a:Word) (n:Nat):Word:=(List.replicate n a).flatten

theorem repeatAppend_rep (f:Word→Word) (hf:WRep f) (n:Nat):WRep (fun w=>repeatAppend (f w) n) := by
  induction n with
  | zero=>exact ProducerBasic.const_rep []
  | succ n ih=>
    simpa [repeatAppend,List.replicate_succ] using ProducerClockFields.append_rep _ _ hf ih

theorem repeatAppend_length (a:Word) (n:Nat):
    (repeatAppend a n).length=n*a.length := by
  induction n with
  | zero=>simp [repeatAppend]
  | succ n ih=>simp [repeatAppend,List.replicate_succ, Nat.succ_mul,ih,Nat.add_comm]

def startOrdinal (w:Word):Word:=repeatAppend (stateUnary w) 4++nth 1 w

def ordinal : Nat→Word→Word
  | 0,w=>startOrdinal w
  | t+1,w=>repeatAppend (ordinal t w) 3++nth (2+t) w

theorem startOrdinal_rep : WRep startOrdinal :=
  ProducerClockFields.append_rep _ _ (repeatAppend_rep _ stateUnary_rep 4) (nth_rep 1)

theorem ordinal_rep (t:Nat):WRep (ordinal t) := by
  induction t with
  | zero=>exact startOrdinal_rep
  | succ t ih=>exact ProducerClockFields.append_rep _ _ (repeatAppend_rep _ ih 3) (nth_rep (2+t))

def ruleLookup (k:Kind) (w:Word):Word:=
  lookup (pairRaw (ordinal (tapes k) w) (nth (2+tapes k) w))

theorem ruleLookup_rep (k:Kind):WRep (ruleLookup k) :=
  PCMWordCompFull.wordComp lookup (fun w=>pairRaw (ordinal (tapes k) w) (nth (2+tapes k) w)) lookup_rep
    (PCMPairFull.pair _ _ (ordinal_rep _) (nth_rep _))

def addrRecord (q s input:Nat) (work:List Nat) (table:List Word):Word:=
  encode ([oneHot (q+2) s,List.replicate input true]++work.map (fun a=>List.replicate a true)++[encode table])

theorem ordinal_value (q s input:Nat) (work:List Nat) (table:List Word) (hs:s<q+2):
    ∀ t≤work.length,(ordinal t (addrRecord q s input work table)).length=
      scanCode (4*s+input) (work.take t) := by
  intro t ht
  induction t with
  | zero=>
    unfold ordinal startOrdinal stateUnary hotUnary addrRecord
    rw [nth_encode _ _ (by simp),nth_encode _ _ (by simp)]
    change (repeatAppend (List.replicate ((oneHot (q+2) s).findIdx id) true) 4++
      List.replicate input true).length=_
    simp [oneHot_findIdx hs,repeatAppend_length,scanCode]
  | succ t ih=>
    rw [ordinal,List.length_append,repeatAppend_length,ih (by omega)]
    have hlt:t<work.length:=by omega
    have he:nth (2+t) (addrRecord q s input work table)=List.replicate (work.getD t 0) true:=by
      unfold addrRecord
      rw [nth_encode _ _ (by simp;omega)]
      rw [List.getElem_append_left (by simp;omega),List.getElem_append_right (by simp)]
      have he:2+t-([oneHot (q+2) s,List.replicate input true]:List Word).length=t:=by simp
      simp [List.getElem_map,he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt]
    rw [he,List.length_replicate]
    unfold scanCode
    rw [List.take_succ_eq_append_getElem hlt,List.foldl_append]
    simp only [List.foldl_cons,List.foldl_nil,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlt,Option.getD_some]

theorem scanCode_shift (a b:Nat) (work:List Nat):
    scanCode (a+b) work=a*3^work.length+scanCode b work := by
  induction work generalizing a b with
  | nil=>simp [scanCode]
  | cons x xs ih=>
    simp only [scanCode,List.foldl_cons,List.length_cons,Nat.pow_succ]
    have he:3*(a+b)+x=3*a+(3*b+x):=by omega
    rw [he]
    have H:=ih (3*a) (3*b+x)
    unfold scanCode at H
    rw [H]
    ac_rfl

theorem ruleLookup_exact (k:Kind) (q s input:Nat) (work:List Nat) (table:List Word)
    (hs:s<q+2) (hw:work.length=tapes k):
    ruleLookup k (addrRecord q s input work table)=(table[rowIndex k s input work]?).getD [] := by
  unfold ruleLookup
  have he:nth (2+tapes k) (addrRecord q s input work table)=encode table:=by
    unfold addrRecord
    rw [nth_encode _ _ (by simp [hw];omega)]
    rw [List.getElem_append_right (by simp [hw];omega)]
    simp [hw,show 2+tapes k-(tapes k+1+1)=0 by omega]
  rw [he,lookup_encoded,ordinal_value _ _ _ _ _ hs _ (by omega),←hw,List.take_length,
    scanCode_shift,rowIndex,scans,hw]
  congr 2
  ac_rfl

end ATG.PaperII.PCMRecordSelection

#print axioms ATG.PaperII.PCMRecordSelection.rankAt_rep
#print axioms ATG.PaperII.PCMRecordSelection.rankAt_exact
#print axioms ATG.PaperII.PCMRecordSelection.stateUnary_rep
#print axioms ATG.PaperII.PCMRecordSelection.repeatAppend_rep
#print axioms ATG.PaperII.PCMRecordSelection.repeatAppend_length
#print axioms ATG.PaperII.PCMRecordSelection.startOrdinal_rep
#print axioms ATG.PaperII.PCMRecordSelection.ordinal_rep
#print axioms ATG.PaperII.PCMRecordSelection.ruleLookup_rep
#print axioms ATG.PaperII.PCMRecordSelection.ordinal_value
#print axioms ATG.PaperII.PCMRecordSelection.scanCode_shift
#print axioms ATG.PaperII.PCMRecordSelection.ruleLookup_exact
