import PaperIIPCMListNative
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMListScan
open PaperI.Native PCMKernelClosure PCMDecisionTwin PCMListNative
open PCMRight (tape tape_read set_same)
open PCMCutoff (iter iter_add)

theorem compare_read (T N n : Nat) (h:n≤N) (hT:N<T) : (tape T N).getD n 0=(if n=0 then 2 else 1):=by
  rw [tape_read _ _ _ (by omega)];simp [h]

theorem compare_finish (pre : Word) (T N M n m : Nat) (hn:n≤N) (hm:m≤M) (hN:N<T) (hM:M<T)
    (hzero:n=0∨m=0) :
    run pre (C T (pre.length+1) N M n m) 1=
      cfg T (if n=m then q else q+1) (pre.length+1) n m (tape T N) (tape T M) := by
  unfold C run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega))]
  unfold spec action
  dsimp only
  rcases hzero with rfl|rfl
  · by_cases hm':m=0
    · subst m
      have h1:(tape T N).getD 0 0=2:=by rw [compare_read _ _ _ hn hN];rfl
      have h2:(tape T M).getD 0 0=2:=by rw [compare_read _ _ _ hm hM];rfl
      have e1:(tape T N).set 0 2=tape T N:=by rw [←h1,set_same]
      have e2:(tape T M).set 0 2=tape T M:=by rw [←h2,set_same]
      rw [h1,h2]
      simp [e1,e2,moveInput,moveHead]
    · have h1:(tape T N).getD 0 0=2:=by rw [compare_read _ _ _ hn hN];rfl
      have h2:(tape T M).getD m 0=1:=by rw [compare_read _ _ _ hm hM,if_neg hm']
      have e1:(tape T N).set 0 2=tape T N:=by rw [←h1,set_same]
      have e2:(tape T M).set m 1=tape T M:=by rw [←h2,set_same]
      rw [h1,h2]
      simp [e1,e2,hm',Ne.symm hm',moveInput,moveHead]
  · by_cases hn':n=0
    · subst n
      have h1:(tape T N).getD 0 0=2:=by rw [compare_read _ _ _ hn hN];rfl
      have h2:(tape T M).getD 0 0=2:=by rw [compare_read _ _ _ hm hM];rfl
      have e1:(tape T N).set 0 2=tape T N:=by rw [←h1,set_same]
      have e2:(tape T M).set 0 2=tape T M:=by rw [←h2,set_same]
      rw [h1,h2]
      simp [e1,e2,moveInput,moveHead]
    · have h1:(tape T N).getD n 0=1:=by rw [compare_read _ _ _ hn hN,if_neg hn']
      have h2:(tape T M).getD 0 0=2:=by rw [compare_read _ _ _ hm hM];rfl
      have e1:(tape T N).set n 1=tape T N:=by rw [←h1,set_same]
      have e2:(tape T M).set 0 2=tape T M:=by rw [←h2,set_same]
      rw [h1,h2]
      simp [e1,e2,hn',moveInput,moveHead]

theorem compare_step (pre : Word) (T N M n m : Nat) (hn:n≤N) (hm:m≤M) (hN:N<T) (hM:M<T)
    (hp:0<n) (hq:0<m) :
    run pre (C T (pre.length+1) N M n m) 1=C T (pre.length+1) N M (n-1) (m-1) := by
  unfold C run
  simp only [iter]
  rw [step_live _ _ _ _ _ _ _ _ _ (by decide) (good_read _ _ _ (by omega)) (good_read _ _ _ (by omega))]
  have h1:(tape T N).getD n 0=1:=by rw [compare_read _ _ _ hn hN,if_neg (by omega : n≠0)]
  have h2:(tape T M).getD m 0=1:=by rw [compare_read _ _ _ hm hM,if_neg (by omega : m≠0)]
  have e1:(tape T N).set n 1=tape T N:=by rw [←h1,set_same]
  have e2:(tape T M).set m 1=tape T M:=by rw [←h2,set_same]
  rw [h1,h2]
  simp [spec,action,e1,e2,moveInput,moveHead]

theorem compare_run (pre : Word) (T N M n m : Nat) (hn:n≤N) (hm:m≤M) (hN:N<T) (hM:M<T) :
    ∃ t≤n+m+1, ∃ i j,run pre (C T (pre.length+1) N M n m) t=
      cfg T (if n=m then q else q+1) (pre.length+1) i j (tape T N) (tape T M) := by
  induction n generalizing m with
  | zero=>exact ⟨1,by omega,0,m,compare_finish pre T N M 0 m hn hm hN hM (Or.inl rfl)⟩
  | succ n ih=>
    cases m with
    | zero=>exact ⟨1,by omega,n+1,0,compare_finish pre T N M (n+1) 0 hn hm hN hM (Or.inr rfl)⟩
    | succ m=>
      obtain ⟨t,ht,i,j,hr⟩:=ih m (by omega) (by omega)
      refine ⟨1+t,by omega,i,j,?_⟩
      rw [run_add,compare_step pre T N M (n+1) (m+1) hn hm hN hM (by omega) (by omega)]
      simpa using hr

def next (header : Bool) (n m : Nat) (b : Bool) : Bool×Nat×Nat :=
  if header then
    if b then (true,n+1,m) else if n=0 then (true,0,m+1) else (false,n,m)
  else if n=1 then (true,0,m+1) else (false,n-1,m)

def scan : Word→Bool→Nat→Nat→Bool
  | [],h,n,m=>h && (n==m+1)
  | b::w,h,n,m=>let s:=next h n m b;scan w s.1 s.2.1 s.2.2

def cfgMode (T x : Nat) (h : Bool) (n m : Nat) : Config :=
  if h then H T x n m else D T x n m

theorem native_bit (pre w : Word) (b h : Bool) (T n m : Nat) (hn:n<T) (hm:m<T)
    (hvalid:h=false→0<n) :
    ∃ t≤2,run (pre++b::w) (cfgMode T (pre.length+1) h n m) t=
      cfgMode T (pre.length+2) (next h n m b).1 (next h n m b).2.1 (next h n m b).2.2 := by
  have preE:(pre++[b])++w=pre++b::w:=by simp
  have lenE:(pre++[b]).length+1=pre.length+2:=by simp
  cases h with
  | true=>
    cases b with
    | true=>exact ⟨1,by decide,by simpa [cfgMode,next] using head_true pre w T n m hn hm⟩
    | false=>
      by_cases hz:n=0
      · subst n
        refine ⟨2,by decide,?_⟩
        rw [show 2=1+1 by decide,run_add]
        simp only [cfgMode,next,if_true,if_false]
        rw [head_false pre w T 0 m hn hm]
        have he:=data_zero (pre++[false]) w T m hm
        simpa using he
      · exact ⟨1,by decide,by simpa [cfgMode,next,hz] using head_false pre w T n m hn hm⟩
  | false=>
    have hp:=hvalid rfl
    by_cases he:n=1
    · subst n
      refine ⟨2,by decide,?_⟩
      rw [show 2=1+1 by decide,run_add]
      simp [cfgMode,next]
      rw [data_bit pre w b T 1 m hn hp hm]
      have hd:=data_zero (pre++[b]) w T m hm
      simpa using hd
    · exact ⟨1,by decide,by simpa [cfgMode,next,he] using data_bit pre w b T n m hn hp hm⟩

theorem next_bounds (h b : Bool) (n m : Nat) (hv:h=false→0<n) :
   (next h n m b).2.1≤n+1 ∧ (next h n m b).2.2≤m+1 ∧
     ((next h n m b).1=false→0<(next h n m b).2.1) := by
  cases h <;> cases b <;> simp [next] <;> split <;> simp_all <;> omega

theorem end_run (pre : Word) (h : Bool) (T n m : Nat) (hn:n<T) (hm:m<T) (hv:h=false→0<n) :
    ∃ t≤n+m+4,∃ i j A B,run pre (cfgMode T (pre.length+1) h n m) t=
      cfg T (if scan [] h n m then q else q+1) (pre.length+1) i j A B := by
  cases h with
  | false=>
    refine ⟨1,by omega,n,m+1,tape T n,tape T m,?_⟩
    simpa [cfgMode,scan] using data_eof pre T n m hn (hv rfl) hm
  | true=>
    by_cases hz:n=0
    · subst n
      refine ⟨2,by omega,0,m,tape T 0,tape T m,?_⟩
      rw [show 2=1+1 by decide,run_add]
      simp only [cfgMode,if_true]
      rw [head_eof pre T 0 m hn hm]
      simpa [scan] using eof_zero pre T m hm
    · obtain ⟨t,ht,i,j,hr⟩:=compare_run pre T n m (n-1) m (by omega) (by omega) hn hm
      refine ⟨1+(1+t),by omega,i,j,tape T n,tape T m,?_⟩
      rw [run_add]
      simp only [cfgMode,if_true]
      rw [head_eof pre T n m hn hm,run_add,eof_pos pre T n m hn (by omega) hm]
      have he:(n-1=m)↔n=m+1:=by omega
      simpa [scan,he] using hr

theorem scan_run (pre w : Word) (h : Bool) (T n m : Nat)
    (hn:n+w.length<T) (hm:m+w.length<T) (hv:h=false→0<n) :
    ∃ t≤4*w.length+n+m+4,∃ i j A B,run (pre++w) (cfgMode T (pre.length+1) h n m) t=
      cfg T (if scan w h n m then q else q+1) ((pre++w).length+1) i j A B := by
  induction w generalizing pre h n m with
  | nil=>simpa using end_run pre h T n m (by simpa using hn) (by simpa using hm) hv
  | cons b w ih=>
    obtain ⟨hn',hm',hv'⟩:=next_bounds h b n m hv
    obtain ⟨u,hu,hr1⟩:=native_bit pre w b h T n m (by simp at hn;omega) (by simp at hm;omega) hv
    obtain ⟨t,ht,i,j,A,B,hr2⟩:=ih (pre++[b]) (next h n m b).1 (next h n m b).2.1 (next h n m b).2.2
      (by simp at hn;omega) (by simp at hm;omega) hv'
    rw [show (pre++[b])++w=pre++b::w by simp,show (pre++[b]).length+1=pre.length+2 by simp] at hr2
    refine ⟨u+t,by simp;omega,i,j,A,B,?_⟩
    rw [run_add,hr1,hr2]
    rfl

theorem scan_rep : BRep (fun w=>scan w true 0 0) := by
  refine ⟨routine spec 2,fun w=>?_⟩
  let T:=(w.length+2)^3
  have ht:w.length<T:=by unfold T;rw [pow_succ,pow_two];nlinarith
  obtain ⟨t,ht',i,j,A,B,hr⟩:=scan_run [] w true T 0 0 (by simpa using ht) (by simpa using ht) (by decide)
  have hz:run w (cfg T 0 0 0 0 (List.replicate (T+1) 0) (List.replicate (T+1) 0)) (1+t)=
      cfg T (if scan w true 0 0 then q else q+1) (w.length+1) i j A B :=by
    rw [run_add,start]
    simpa [cfgMode] using hr
  apply routine_correct spec 2 w (1+t) (w.length+1) i j A B (scan w true 0 0)
  · simp at ht' ⊢;rw [pow_succ,pow_two];nlinarith
  · exact hz

#print axioms native_bit
#print axioms scan_run
#print axioms scan_rep
end ATG.PaperII.PCMListScan
