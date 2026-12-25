import PaperIIPCMListCountRun
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMListCountSemantics
open PaperI.Native PCMKernelClosure PCMListScan PCMListCountRun ConePack

theorem count_header (k n m : Nat) (w : Word) :
    count (List.replicate k true++w) true n m=count w true (n+k) m := by
  induction k generalizing n with
  | zero=>simp
  | succ k ih=>
    simp [List.replicate_succ,count,next]
    rw [ih]
    congr 1
    omega

theorem count_payload (a w : Word) (m : Nat) (ha:0<a.length) :
    count (a++w) false a.length m=count w true 0 (m+1) := by
  induction a with
  | nil=>simp at ha
  | cons b a ih=>
    cases a with
    | nil=>simp [count,next]
    | cons c a=>
      have hlen: (c::a).length+1≠1:=by simp
      have hlen':a.length+1+1≠1:=by omega
      simpa [count,next,hlen,hlen'] using ih (by simp)

theorem count_frame (a w : Word) (m : Nat) :
    count (List.replicate a.length true++[false]++a++w) true 0 m=count w true 0 (m+1) := by
  rw [List.append_assoc,List.append_assoc,count_header]
  cases a with
  | nil=>simp [count,next]
  | cons b a=>
    have h:=count_payload (b::a) w m (by simp)
    simpa [count,next] using h

theorem count_encoded (ls : List Word) (m : Nat) :
    count (encode ls++List.replicate m true) true 0 m=m+ls.length := by
  induction ls generalizing m with
  | nil=>
    rw [encode,PCMListSemantics.marker_tail,←List.append_nil (List.replicate (m+1) true),count_header]
    simp [count]
  | cons a ls ih=>
    rw [PCMListSemantics.encode_cons]
    have he:List.replicate a.length true++[false]++a++encode ls++[true]++List.replicate m true=
      List.replicate a.length true++[false]++a++(encode ls++List.replicate (m+1) true):=by
      simp [List.append_assoc,List.replicate_succ]
    rw [he,count_frame,ih]
    simp;omega

theorem count_valid (w : Word) (h:scan w true 0 0=true) :
    count w true 0 0=((decode w).getD []).length := by
  have hv:(decode w).isSome=true:=by rw [←PCMListSemantics.scan_decode,h]
  cases he:decode w with
  | none=>simp [he] at hv
  | some ls=>
    have hw:=decode_sound w ls he
    rw [←hw]
    have hc:=count_encoded ls 0
    simpa [decode_complete] using hc

#print axioms count_encoded
#print axioms count_valid
end ATG.PaperII.PCMListCountSemantics
