import PaperIIPCMFlagsScan
import PaperIIPCMGateWord
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMFlagsFull
open PaperI.Native PCMKernelClosure PCMFlagsScan PCMFlagsNative ConePack

theorem header_irrel (w : Word) (n : Nat) (b : Bool) : scan w true n b=scan w true n false := by cases w <;> rfl

theorem scan_header (k n : Nat) (w : Word) :
    scan (List.replicate k true++w) true n false=scan w true (n+k) false :=by
  induction k generalizing n with
  | zero=>simp
  | succ k ih=>
    simp [List.replicate_succ,scan]
    rw [ih]
    congr 1
    omega

theorem scan_payload (a w : Word) (single : Bool) (ha:0<a.length) :
    scan (a++w) false a.length single=emit single (a.headD false)++scan w true 0 false :=by
  induction a generalizing single with
  | nil=>simp at ha
  | cons b a ih=>
    cases a with
    | nil=>simp [scan]
    | cons c a=>
      have hlen:a.length+1+1≠1:=by omega
      have hr:=ih false (by simp)
      simp [scan,hlen,emit] at hr ⊢
      rw [hr]

def item (a : Word) : Word := if a==[true] then [true] else []

theorem scan_frame (a w : Word) :
    scan (List.replicate a.length true++[false]++a++w) true 0 false=
      item a++scan w true 0 false :=by
  rw [List.append_assoc,List.append_assoc,scan_header]
  cases a with
  | nil=>simp [scan,item]
  | cons b a=>
    cases a with
    | nil=>cases b <;> simp [scan,item,emit]
    | cons c a=>
      have hlen:a.length+1+1≠1:=by omega
      have he:=scan_payload (b::c::a) w false (by simp)
      simpa [scan,item,hlen,emit] using he

def countTrue (ls : List Word) : Word := List.replicate (ls.filter fun w=>w==[true]).length true

theorem count_cons (a : Word) (ls : List Word) : countTrue (a::ls)=item a++countTrue ls :=by
  unfold countTrue item
  by_cases h:a==[true]
  · simp [h]
    rw [List.replicate_succ]
  · simp [h]

theorem scan_encoded (ls : List Word) (m : Nat) :
    scan (encode ls++List.replicate m true) true 0 false=countTrue ls :=by
  induction ls generalizing m with
  | nil=>
    rw [encode,PCMListSemantics.marker_tail,←List.append_nil (List.replicate (m+1) true),scan_header]
    rfl
  | cons a ls ih=>
    rw [PCMListSemantics.encode_cons]
    have he:List.replicate a.length true++[false]++a++encode ls++[true]++List.replicate m true=
        List.replicate a.length true++[false]++a++(encode ls++List.replicate (m+1) true):=by
      simp [List.append_assoc,List.replicate_succ]
    rw [he,scan_frame,ih,count_cons]

def tally (w : Word):Word := countTrue ((decode w).getD [])

theorem tally_exact (w : Word) :
    PCMGateWord.gateWord (asBit ((decode w).isSome)++scan w true 0 false)=tally w :=by
  cases he:decode w with
  | none=>simp [PCMGateWord.gateWord,asBit,tally,he,countTrue]
  | some ls=>
    have hw:=decode_sound w ls he
    have hg:=scan_encoded ls 0
    simp only [List.replicate_zero,List.append_nil,hw] at hg
    simp [PCMGateWord.gateWord,asBit,tally,he,hg]

theorem count_rep : WRep tally :=by
  have hb:=PCMBoolWordFull.boolWord _ PCMListSemantics.listOK_rep
  have h:=ProducerClockFields.append_rep _ _ hb tally_rep
  have hr:=PCMWordCompFull.wordComp _ _ PCMGateWord.gateWord_rep h
  have eq:(fun w=>PCMGateWord.gateWord (asBit ((decode w).isSome)++scan w true 0 false))=tally:=funext tally_exact
  rw [eq] at hr
  exact hr

def allTrue (w : Word) : Bool := (decode w).isSome && tally w==PCMListCountFull.listLength w
def anyTrue (w : Word) : Bool := !(tally w==[])

theorem all_rep : BRep allTrue :=by
  have h:=PCMPairFull.pair _ _ count_rep PCMListCountFull.count_rep
  have he:=PCMBooleanComp.boolComp _ _ PCMEquality.eq_rep h
  have hb:BRep (fun w=>tally w==PCMListCountFull.listLength w):=by simpa [eqPair,left_pair,right_pair] using he
  exact PCMConjunctionFull.conjunction _ _ PCMListSemantics.listOK_rep hb

theorem any_rep : BRep anyTrue :=by
  have h:=PCMBooleanComp.boolComp _ _ (PCMRecordLocal.eqConst_rep []) count_rep
  exact PCMBooleanClosure.complement _ h

theorem tally_encoded (ls : List Word) : tally (encode ls)=countTrue ls:=by simp [tally,decode_complete]

#print axioms scan_encoded
#print axioms count_rep
#print axioms all_rep
#print axioms any_rep
end ATG.PaperII.PCMFlagsFull
