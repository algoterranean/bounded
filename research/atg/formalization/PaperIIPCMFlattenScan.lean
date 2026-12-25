import PaperIIPCMFlattenNative
set_option maxHeartbeats 1000000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMFlattenScan
open PaperI.Native PCMKernelClosure PCMFlattenNative PCMSearchTwin
open PCMRight (tape)
open PCMClockSplice (zeroTape)
open PCMCutoff (iter iter_add)

def scan : Word→Bool→Nat→Bool→Word
  | [],_,_,_=>[]
  | b::w,h,n,single=>
    if h then
      if b then scan w true (n+1) false
      else if n=0 then scan w true 0 false
      else scan w false n (n==1)
    else emit single b ++ (if n=1 then scan w true 0 false else scan w false (n-1) false)

def cfgMode (T x : Nat) (h : Bool) (n : Nat) (single : Bool) (out : Word) : Config :=
  if h then H T x n out else D T x n single out

theorem scan_run (pre w : Word) (h : Bool) (T n : Nat) (single : Bool) (out : Word)
    (hn:n+w.length<T) (hv:h=false→0<n) :
    ∃ t≤2*w.length+1,∃ x k A,
      run (pre++w) (cfgMode T (pre.length+1) h n single out) t=
      cfg T q x k 0 A (zeroTape T) (mark (out++scan w h n single)) := by
  induction w generalizing pre h n single out with
  | nil=>
    cases h with
    | true=>exact ⟨1,by simp,pre.length+1,n+1,tape T n,
        by simpa [cfgMode,scan] using head_eof pre T n (by simpa using hn) out⟩
    | false=>exact ⟨1,by simp,pre.length+1,n,tape T n,
        by simpa [cfgMode,scan] using data_eof pre single T n (by simpa using hn) (hv rfl) out⟩
  | cons b w ih=>
    have hlen:n+w.length+1<T:=by simpa [Nat.add_assoc] using hn
    have preE:(pre++[b])++w=pre++b::w:=by simp
    have lenE:(pre++[b]).length+1=pre.length+2:=by simp
    cases h with
    | true=>
      cases b with
      | true=>
        obtain ⟨t,ht,x,k,A,hr⟩:=ih (pre++[true]) true (n+1) false out (by omega) (by simp)
        rw [show (pre++[true])++w=pre++true::w by simp,show (pre++[true]).length+1=pre.length+2 by simp] at hr
        refine ⟨1+t,by simp;omega,x,k,A,?_⟩
        rw [run_add]
        simp only [cfgMode,if_true,scan]
        rw [head_true pre w T n (by omega) out]
        simpa [cfgMode] using hr
      | false=>
        by_cases hz:n=0
        · subst n
          obtain ⟨t,ht,x,k,A,hr⟩:=ih (pre++[false]) true 0 false out (by omega) (by simp)
          rw [show (pre++[false])++w=pre++false::w by simp,show (pre++[false]).length+1=pre.length+2 by simp] at hr
          refine ⟨1+(1+t),by simp;omega,x,k,A,?_⟩
          rw [run_add]
          simp only [cfgMode,if_true]
          rw [head_false pre w T 0 (by omega) out,run_add]
          have he:=data_zero (pre++[false]) w T (by omega) out
          rw [show (pre++[false])++w=pre++false::w by simp,show (pre++[false]).length+1=pre.length+2 by simp] at he
          simpa [cfgMode,scan,he] using (show run (pre++false::w) (H T (pre.length+2) 0 out) t=
            cfg T q x k 0 A (zeroTape T) (mark (out++scan w true 0 false)) by simpa [cfgMode] using hr)
        · obtain ⟨t,ht,x,k,A,hr⟩:=ih (pre++[false]) false n (n==1) out (by omega) (by omega)
          rw [show (pre++[false])++w=pre++false::w by simp,show (pre++[false]).length+1=pre.length+2 by simp] at hr
          refine ⟨1+t,by simp;omega,x,k,A,?_⟩
          rw [run_add]
          simp only [cfgMode,if_true]
          rw [head_false pre w T n (by omega) out]
          simpa [cfgMode,scan,hz] using hr
    | false=>
      have hp:=hv rfl
      let out':=out++emit single b
      by_cases hn1:n=1
      · subst n
        obtain ⟨t,ht,x,k,A,hr⟩:=ih (pre++[b]) true 0 false out' (by omega) (by simp)
        rw [preE,lenE] at hr
        refine ⟨1+(1+t),by simp;omega,x,k,A,?_⟩
        rw [run_add]
        change run (pre++b::w) (run (pre++b::w) (D T (pre.length+1) 1 single out) 1) (1+t)=_
        rw [data_bit pre w b single T 1 (by omega) hp out,run_add]
        have he:=data_zero (pre++[b]) w T (by omega) out'
        rw [preE,lenE] at he
        rw [he]
        simpa [cfgMode,scan,out',List.append_assoc] using hr
      · obtain ⟨t,ht,x,k,A,hr⟩:=ih (pre++[b]) false (n-1) false out' (by omega) (by omega)
        rw [preE,lenE] at hr
        refine ⟨1+t,by simp;omega,x,k,A,?_⟩
        rw [run_add]
        change run (pre++b::w) (run (pre++b::w) (D T (pre.length+1) n single out) 1) t=_
        rw [data_bit pre w b single T n (by omega) hp out]
        simpa [cfgMode,scan,hn1,out',List.append_assoc] using hr

theorem flattenScan_rep : WRep (fun w=>scan w true 0 false) :=by
  apply PCMTotalSerial.to_WRep
  refine ⟨spec,2,by decide,?_⟩
  intro F T hT
  have hLen:F.length<T:=by
    have h:(F.length+2)^2>F.length:=by rw [pow_two];nlinarith
    omega
  obtain ⟨t,ht,x,k,A,hr⟩:=scan_run [] F true T 0 false [] (by simp;omega) (by decide)
  have hRun:run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) (1+t)=
      cfg T q x k 0 A (zeroTape T) (mark (scan F true 0 false)):=by
    rw [run_add,start]
    simpa [cfgMode] using hr
  refine ⟨1+t,by rw [pow_two];nlinarith,?_,?_⟩
  · change (run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) _).state=q
    rw [hRun];rfl
  · change (run F (cfg T 0 0 0 0 (zeroTape T) (zeroTape T) []) _).output=_
    rw [hRun];rfl

#print axioms scan_run
#print axioms flattenScan_rep
end ATG.PaperII.PCMFlattenScan
