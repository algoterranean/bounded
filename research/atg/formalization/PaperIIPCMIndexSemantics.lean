import PaperIIPCMIndexScan
import PaperIIConePack

/-! Pure exact interpretation of the physical indexed list reader.
Any unused nested terminal markers are literal ones; malformed default
handling remains separate from the list grammar guard. -/
namespace ATG.PaperII.PCMIndexSemantics
open PaperI.Native PCMIndexScan PCMIndexNative ConePack
set_option maxHeartbeats 500000
set_option linter.unusedSimpArgs false

theorem scan_header (k n m:Nat) (tail:Word) :
    scan (List.replicate k true++tail) true n m=scan tail true (n+k) m := by
  induction k generalizing n with
  | zero=>simp
  | succ k ih=>
    rw [List.replicate_succ,List.cons_append,scan,if_pos rfl,if_pos rfl,ih]
    rw [show n+1+k=n+(k+1) by omega]

theorem scan_data (w tail:Word) (m:Nat) (hw:w≠[]) :
    scan (w++tail) false w.length m=
      if m=0 then w else scan tail true 0 (m-1) := by
  induction w with
  | nil=>contradiction
  | cons b w ih=>
    cases w with
    | nil=>
      cases m <;> simp [scan,delta]
    | cons c ws=>
      have hne : (c::ws : Word)≠[]:=by simp
      have h:=ih hne
      rw [List.cons_append,scan]
      simp only [Bool.false_eq_true,if_false,List.length_cons,show (ws.length+1+1:Nat)≠1 by omega,Nat.add_sub_cancel]
      change scan (c::ws++tail) false (ws.length+1) m=_ at h
      rw [h]
      by_cases hm:m=0 <;> simp [delta,hm]

theorem scan_field (w tail:Word) (m:Nat) :
    scan (List.replicate w.length true++[false]++w++tail) true 0 m=
      if m=0 then w else scan tail true 0 (m-1) := by
  rw [List.append_assoc,List.append_assoc,scan_header]
  simp only [Nat.zero_add,List.singleton_append,scan,if_pos rfl,if_false]
  cases w with
  | nil=>simp
  | cons b ws=>
    simp only [List.length_cons,Nat.add_one_ne_zero,if_false]
    exact scan_data (b::ws) tail m (by simp)

theorem scan_encoded (ls:List Word) (k i:Nat) :
    scan (encode ls++List.replicate k true) true 0 i=(ls[i]?).getD [] := by
  induction ls generalizing k i with
  | nil=>
    change scan ([true]++List.replicate k true) true 0 i=[]
    rw [show [true]++List.replicate k true=List.replicate (k+1) true by rfl]
    rw [show List.replicate (k+1) true=List.replicate (k+1) true++[] by simp,scan_header]
    rfl
  | cons w ls ih=>
    have he:encode (w::ls)++List.replicate k true=
        List.replicate w.length true++[false]++w++(encode ls++List.replicate (k+1) true) := by
      change RawParser.pairEncode w (encode ls)++List.replicate k true=_
      simp [RawParser.pairEncode,mark,List.append_assoc,List.replicate_succ]
    rw [he,scan_field]
    cases i with
    | zero=>simp
    | succ i=>simp [ih]

theorem scan_encoded_raw (ls:List Word) (i:Nat) :
    scan (encode ls) true 0 i=(ls[i]?).getD [] := by
  simpa using scan_encoded ls 0 i

theorem prefScan_header (k m:Nat) (tail:Word) :
    prefScan (List.replicate k true++[false]++tail) m=scan tail true 0 (m+k) := by
  induction k generalizing m with
  | zero=>simp [prefScan]
  | succ k ih=>
    rw [List.replicate_succ,List.cons_append,List.cons_append,prefScan,if_pos rfl,ih]
    rw [show m+1+k=m+(k+1) by omega]

theorem prefScan_encoded (ls:List Word) (i:Nat) :
    prefScan (List.replicate i true++[false]++encode ls) 0=(ls[i]?).getD [] := by
  rw [prefScan_header,Nat.zero_add,scan_encoded_raw]

#print axioms scan_header
#print axioms scan_data
#print axioms scan_field
#print axioms scan_encoded
#print axioms scan_encoded_raw
#print axioms prefScan_header
#print axioms prefScan_encoded
end ATG.PaperII.PCMIndexSemantics
