import PaperIIPCMFlattenScan
import PaperIIPCMGateWord
/-! Genuine ordinary native flattening of a dynamically long list of
framed words. The payload is streamed with real countdown, then the
whole output is gated by the already proved exact packed-list parser.
This lets the actual parameter table emit a flat serialized table
instead of a list of separately framed fields. -/
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMFlattenFull
open PaperI.Native PCMKernelClosure PCMFlattenScan PCMFlattenNative ConePack

theorem header_irrel (w : Word) (n : Nat) (b : Bool) : scan w true n b=scan w true n false :=by
  cases w <;> rfl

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
    scan (a++w) false a.length single=a++scan w true 0 false :=by
  induction a generalizing single with
  | nil=>simp at ha
  | cons b a ih=>
    cases a with
    | nil=>simp [scan,emit]
    | cons c a=>
      have hlen:a.length+1+1≠1:=by omega
      have hr:=ih false (by simp)
      simp [scan,hlen,emit] at hr ⊢
      rw [hr]

theorem scan_frame (a w : Word) :
    scan (List.replicate a.length true++[false]++a++w) true 0 false=
      a++scan w true 0 false :=by
  rw [List.append_assoc,List.append_assoc,scan_header]
  cases a with
  | nil=>simp [scan]
  | cons b a=>
    simp only [List.length_cons,Nat.zero_add,List.singleton_append,scan]
    exact scan_payload (b::a) w _ (by simp)

theorem scan_encoded (ls : List Word) (m : Nat) :
    scan (encode ls++List.replicate m true) true 0 false=ls.flatten :=by
  induction ls generalizing m with
  | nil=>
    rw [encode,PCMListSemantics.marker_tail,←List.append_nil (List.replicate (m+1) true),scan_header]
    rfl
  | cons a ls ih=>
    rw [PCMListSemantics.encode_cons]
    have he:List.replicate a.length true++[false]++a++encode ls++[true]++List.replicate m true=
        List.replicate a.length true++[false]++a++(encode ls++List.replicate (m+1) true):=by
      simp [List.append_assoc,List.replicate_succ]
    rw [he,scan_frame,ih]
    rfl

def flatten (w : Word):Word := ((decode w).getD []).flatten

theorem flatten_exact (w : Word) :
    PCMGateWord.gateWord (asBit ((decode w).isSome)++scan w true 0 false)=flatten w :=by
  cases he:decode w with
  | none=>simp [PCMGateWord.gateWord,asBit,flatten,he]
  | some ls=>
    have hw:=decode_sound w ls he
    have hg:=scan_encoded ls 0
    simp only [List.replicate_zero,List.append_nil,hw] at hg
    simp [PCMGateWord.gateWord,asBit,flatten,he,hg]

theorem flatten_rep : WRep flatten :=by
  have hb:=PCMBoolWordFull.boolWord _ PCMListSemantics.listOK_rep
  have h:=ProducerClockFields.append_rep _ _ hb flattenScan_rep
  have hr:=PCMWordCompFull.wordComp _ _ PCMGateWord.gateWord_rep h
  have eq:(fun w=>PCMGateWord.gateWord (asBit ((decode w).isSome)++scan w true 0 false))=flatten:=funext flatten_exact
  rw [eq] at hr
  exact hr

theorem flatten_encoded (ls : List Word) : flatten (encode ls)=ls.flatten:=by
  simp [flatten,decode_complete]

#print axioms scan_frame
#print axioms scan_encoded
#print axioms flatten_exact
#print axioms flatten_rep
#print axioms flatten_encoded
end ATG.PaperII.PCMFlattenFull
