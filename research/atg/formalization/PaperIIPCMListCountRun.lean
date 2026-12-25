import PaperIIPCMListSemantics
set_option maxHeartbeats 1000000
namespace ATG.PaperII.PCMListCountRun
open PaperI.Native PCMKernelClosure PCMListScan PCMListNative PCMDecisionTwin
open PCMRight (tape)

def count : Word→Bool→Nat→Nat→Nat
  | [],_,_,m=>m
  | b::w,h,n,m=>let s:=next h n m b;count w s.1 s.2.1 s.2.2

theorem compare_equal (pre : Word) (T N M k : Nat) (hn:k≤N) (hm:k≤M) (hN:N<T) (hM:M<T) :
    run pre (C T (pre.length+1) N M k k) (k+1)=
      cfg T q (pre.length+1) 0 0 (tape T N) (tape T M) := by
  induction k with
  | zero=>simpa using compare_finish pre T N M 0 0 hn hm hN hM (Or.inl rfl)
  | succ k ih=>
    rw [show k+1+1=1+(k+1) by omega,run_add,compare_step pre T N M (k+1) (k+1) hn hm hN hM (by omega) (by omega)]
    simpa using ih (by omega) (by omega)

theorem accept_end (pre : Word) (T m : Nat) (hm:m+1<T) :
    run pre (H T (pre.length+1) (m+1) m) (m+3)=
      cfg T q (pre.length+1) 0 0 (tape T (m+1)) (tape T m) := by
  rw [show m+3=1+(1+(m+1)) by omega,run_add,head_eof pre T (m+1) m hm (by omega),
    run_add,eof_pos pre T (m+1) m hm (by omega) (by omega)]
  simpa using compare_equal pre T (m+1) m m (by omega) (by omega) hm (by omega)

theorem accept_count (pre w : Word) (h : Bool) (T n m : Nat)
    (hn:n+w.length<T) (hm:m+w.length<T) (hv:h=false→0<n) (ha:scan w h n m=true) :
    ∃ t≤4*w.length+n+m+4,
      run (pre++w) (cfgMode T (pre.length+1) h n m) t=
      cfg T q ((pre++w).length+1) 0 0
        (tape T (count w h n m+1)) (tape T (count w h n m)) := by
  induction w generalizing pre h n m with
  | nil=>
    cases h with
    | false=>simp [scan] at ha
    | true=>
      have he:n=m+1:=by simpa [scan] using ha
      subst n
      exact ⟨m+3,by simp;omega,by simpa [cfgMode,count] using accept_end pre T m (by simpa using hn)⟩
  | cons b w ih=>
    obtain ⟨hn',hm',hv'⟩:=next_bounds h b n m hv
    obtain ⟨u,hu,hr1⟩:=native_bit pre w b h T n m (by simp at hn;omega) (by simp at hm;omega) hv
    obtain ⟨t,ht,hr2⟩:=ih (pre++[b]) (next h n m b).1 (next h n m b).2.1 (next h n m b).2.2
      (by simp at hn;omega) (by simp at hm;omega) hv' (by simpa [scan] using ha)
    rw [show (pre++[b])++w=pre++b::w by simp,show (pre++[b]).length+1=pre.length+2 by simp] at hr2
    refine ⟨u+t,by simp;omega,?_⟩
    rw [run_add,hr1,hr2]
    rfl

theorem count_bound (w : Word) (h : Bool) (n m : Nat) : count w h n m≤m+w.length := by
  induction w generalizing h n m with
  | nil=>simp [count]
  | cons b w ih=>
    have hh:(next h n m b).2.2≤m+1:=by cases h <;> cases b <;> simp [next] <;> split <;> simp
    have he:=ih (next h n m b).1 (next h n m b).2.1 (next h n m b).2.2
    simp only [count,List.length_cons]
    omega

#print axioms compare_equal
#print axioms accept_count
#print axioms count_bound
end ATG.PaperII.PCMListCountRun
