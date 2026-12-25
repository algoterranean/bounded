import PaperIIPCMIndexNative
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMIndexScan
open PaperI.Native PCMKernelClosure PCMIndexNative PCMSearchTwin
open PCMRight (tape)
open PCMClockSplice (zeroTape)
open PCMCutoff (iter iter_add)

def scan : Word→Bool→Nat→Nat→Word
  | [],_,_,_=>[]
  | b::w,h,n,m=>
    if h then
      if b then scan w true (n+1) m
      else if n=0 then if m=0 then [] else scan w true 0 (m-1)
      else scan w false n m
    else delta m b ++
      (if n=1 then if m=0 then [] else scan w true 0 (m-1)
       else scan w false (n-1) m)

def prefScan : Word→Nat→Word
  | [],_=>[]
  | b::w,m=>if b then prefScan w (m+1) else scan w true 0 m

def cfgMode (T x : Nat) (h : Bool) (n m : Nat) (out : Word) : Config :=
  if h then H T x n m out else D T x n m out

theorem scan_run (pre w : Word) (h : Bool) (T n m : Nat) (out : Word)
    (hn:n+w.length<T) (hm:m<T) (hv:h=false→0<n) :
    ∃ t≤2*w.length+1,∃ x k l A B,
      run (pre++w) (cfgMode T (pre.length+1) h n m out) t=
      cfg T q x k l A B (mark (out++scan w h n m)) := by
  induction w generalizing pre h n m out with
  | nil=>
    cases h with
    | true=>
      exact ⟨1,by simp,pre.length+1,n+1,m,tape T n,tape T m,
        by simpa [cfgMode,scan] using head_eof pre T n m (by simpa using hn) hm out⟩
    | false=>
      exact ⟨1,by simp,pre.length+1,n,m,tape T n,tape T m,
        by simpa [cfgMode,scan] using data_eof pre T n m (by simpa using hn) (hv rfl) hm out⟩
  | cons b w ih=>
    have hlen : n+w.length+1<T:=by simpa [Nat.add_assoc] using hn
    have preE:(pre++[b])++w=pre++b::w:=by simp
    have lenE:(pre++[b]).length+1=pre.length+2:=by simp
    cases h with
    | true=>
      cases b with
      | true=>
        obtain ⟨t,ht,x,k,l,A,B,hr⟩:=ih (pre++[true]) true (n+1) m out (by omega) hm (by simp)
        rw [show (pre++[true])++w=pre++true::w by simp,show (pre++[true]).length+1=pre.length+2 by simp] at hr
        refine ⟨1+t,by simp;omega,x,k,l,A,B,?_⟩
        rw [run_add]
        simp only [cfgMode,if_true,scan]
        rw [head_true pre w T n m (by omega) hm out]
        simpa [cfgMode] using hr
      | false=>
        by_cases hz:n=0
        · subst n
          by_cases hm0:m=0
          · subst m
            refine ⟨2,by simp;omega,pre.length+2,0,0,tape T 0,tape T 0,?_⟩
            rw [show 2=1+1 by decide,run_add]
            simp only [cfgMode,if_true]
            rw [head_false pre w T 0 0 (by omega) hm out]
            have he:=data_finish (pre++[false]) w T (by omega) out
            rw [show (pre++[false])++w=pre++false::w by simp,show (pre++[false]).length+1=pre.length+2 by simp] at he
            simpa [scan] using he
          · obtain ⟨t,ht,x,k,l,A,B,hr⟩:=ih (pre++[false]) true 0 (m-1) out (by omega) (by omega) (by simp)
            rw [show (pre++[false])++w=pre++false::w by simp,show (pre++[false]).length+1=pre.length+2 by simp] at hr
            refine ⟨1+(1+t),by simp;omega,x,k,l,A,B,?_⟩
            rw [run_add]
            simp only [cfgMode,if_true]
            rw [head_false pre w T 0 m (by omega) hm out,run_add]
            have he:=data_skip (pre++[false]) w T m (by omega) hm out
            rw [show (pre++[false])++w=pre++false::w by simp,show (pre++[false]).length+1=pre.length+2 by simp] at he
            rw [he]
            simpa [cfgMode,scan,hm0] using hr
        · obtain ⟨t,ht,x,k,l,A,B,hr⟩:=ih (pre++[false]) false n m out (by omega) hm (by omega)
          rw [show (pre++[false])++w=pre++false::w by simp,show (pre++[false]).length+1=pre.length+2 by simp] at hr
          refine ⟨1+t,by simp;omega,x,k,l,A,B,?_⟩
          rw [run_add]
          simp only [cfgMode,if_true]
          rw [head_false pre w T n m (by omega) hm out]
          simpa [cfgMode,scan,hz] using hr
    | false=>
      have hp:=hv rfl
      let out':=out++delta m b
      by_cases hn1:n=1
      · subst n
        by_cases hm0:m=0
        · subst m
          refine ⟨2,by simp;omega,pre.length+2,0,0,tape T 0,tape T 0,?_⟩
          rw [show 2=1+1 by decide,run_add]
          have he:=data_bit pre w b T 1 0 (by omega) hp hm out
          change run (pre++b::w) (run (pre++b::w) (D T (pre.length+1) 1 0 out) 1) 1=_
          rw [he]
          have hf:=data_finish (pre++[b]) w T (by omega) out'
          rw [preE,lenE] at hf
          simpa [out',scan,delta] using hf
        · obtain ⟨t,ht,x,k,l,A,B,hr⟩:=ih (pre++[b]) true 0 (m-1) out' (by omega) (by omega) (by simp)
          rw [preE,lenE] at hr
          refine ⟨1+(1+t),by simp;omega,x,k,l,A,B,?_⟩
          rw [run_add]
          change run (pre++b::w) (run (pre++b::w) (D T (pre.length+1) 1 m out) 1) (1+t)=_
          rw [data_bit pre w b T 1 m (by omega) hp hm out,run_add]
          have he:=data_skip (pre++[b]) w T m (by omega) hm out'
          rw [preE,lenE] at he
          rw [he]
          simpa [cfgMode,scan,hm0,out',List.append_assoc] using hr
      · obtain ⟨t,ht,x,k,l,A,B,hr⟩:=ih (pre++[b]) false (n-1) m out' (by omega) hm (by omega)
        rw [preE,lenE] at hr
        refine ⟨1+t,by simp;omega,x,k,l,A,B,?_⟩
        rw [run_add]
        change run (pre++b::w) (run (pre++b::w) (D T (pre.length+1) n m out) 1) t=_
        rw [data_bit pre w b T n m (by omega) hp hm out]
        simpa [cfgMode,scan,hn1,out',List.append_assoc] using hr

theorem prefix_run (pre w : Word) (T m : Nat) (hm:m+w.length<T) :
    ∃ t≤2*w.length+1, ∃ x k l A B,
      run (pre++w) (P T (pre.length+1) m) t=
      cfg T q x k l A B (mark (prefScan w m)) := by
  induction w generalizing pre m with
  | nil=>
    exact ⟨1,by simp,pre.length+1,1,m+1,tape T 0,tape T m,
      by simpa [prefScan] using prefix_eof pre T m (by simpa using hm)⟩
  | cons b w ih=>
    have hLen:m+w.length+1<T:=by simpa [Nat.add_assoc] using hm
    cases b with
    | true=>
      obtain ⟨t,ht,x,k,l,A,B,hr⟩:=ih (pre++[true]) (m+1) (by omega)
      rw [show (pre++[true])++w=pre++true::w by simp,show (pre++[true]).length+1=pre.length+2 by simp] at hr
      refine ⟨1+t,by simp;omega,x,k,l,A,B,?_⟩
      rw [run_add,prefix_true pre w T m (by omega)]
      simpa [prefScan] using hr
    | false=>
      obtain ⟨t,ht,x,k,l,A,B,hr⟩:=scan_run (pre++[false]) w true T 0 m [] (by simp;omega) (by omega) (by decide)
      rw [show (pre++[false])++w=pre++false::w by simp,show (pre++[false]).length+1=pre.length+2 by simp] at hr
      refine ⟨1+t,by simp;omega,x,k,l,A,B,?_⟩
      rw [run_add,prefix_false pre w T m (by omega)]
      simpa [prefScan,cfgMode] using hr

theorem prefix_rep : WRep (fun w=>prefScan w 0) := by
  apply PCMTotalSerial.to_WRep
  refine ⟨spec,2,by decide,?_⟩
  intro F T hT
  have hLen:F.length<T:=by
    have h:(F.length+2)^2>F.length:=by rw [pow_two];nlinarith
    omega
  obtain ⟨t,ht,x,k,l,A,B,hr⟩:=prefix_run [] F T 0 (by simp;omega)
  have hRun:run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (1+t)=
      cfg T q x k l A B (mark (prefScan F 0)):=by
    rw [run_add,start]
    simpa using hr
  refine ⟨1+t,by rw [pow_two];nlinarith,?_,?_⟩
  · change (run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) _).state=q
    rw [hRun];rfl
  · change (run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) _).output=_
    rw [hRun];rfl

#print axioms scan_run
#print axioms prefix_run
#print axioms prefix_rep
end ATG.PaperII.PCMIndexScan
