import PaperISparseEOF1073
import PaperISparseMismatch1073

/-! Actual sparse diagonal horizon: all raw words through the precise
horizon, genuine frozen terminal and independently bounded time. -/
namespace PaperI.SparseTerminal1073
open PaperI.Native PaperI.SparseCounterCode1072 PaperI.SparseCounterCarry1072
open PaperI.SparseCounterInit1072 PaperI.SparseAmortization1072 PaperI.SparseLongScan1072
open PaperI.SparseEnumeration1072 PaperI.SparseDigits1073 PaperI.SparseEOF1073 PaperI.SparseMismatch1073
open PaperI.NativeSATTape PaperI.NativeSATEnumeration
open ATG.BinaryPVCut ATG.BinaryPVNamedPowerExact
open ATG.PaperII.PCMCounter
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

theorem label_correct (s n k:Nat)(r:Bits)(hn:16≤n)
    (he:n.bits=List.replicate k false++true::r):
    (if r=[]∧3≤k then D s (sparseWord (k-2)) else false)=D s (List.replicate n false):=by
  by_cases hr:r=[]
  · subst r
    have hval:=decode_bits n
    rw [he,decode_zero_mark] at hval
    have hk:3≤k:=by
      by_contra hh
      have hlt:2^k≤2^2:=Nat.pow_le_pow_right (by decide) (by omega)
      omega
    rw [if_pos ⟨rfl,hk⟩]
    simp [sparseWord,show k-2+2=k by omega,hval]
  · rw [if_neg (fun h=>hr h.1)]
    have hd:distinguished (List.replicate n false)≠true:=by
      intro hd
      obtain ⟨j,hj,hf⟩:=(distinguished_iff _).mp hd
      have hn':n=2^(j+2):=by simpa [sparseWord] using congrArg List.length hf
      have h:= (pow_iff_first_one n k r he).mp ⟨j+2,hn'⟩
      exact hr h
    unfold D
    cases hh:distinguished (List.replicate n false) <;>simp_all

theorem long_terminal (s J n T:Nat)(hn:16≤n)(hJ:n≤2^(J+2))(hT:n<T):
    ∃ t h a,t≤5*n+3 ∧ t≤(n+2)^2 ∧
      iter (step .search (some (nativeCode s J)) (List.replicate n false))
        (initial .search (some (nativeCode s J)) T) t=
      cfg T (termState J (D s (List.replicate n false))) (n+1) h (tapeWord T a) []:=by
  let a:=counter initialDigits (n-16)
  let t:=28+elapsed initialDigits (n-16)
  have hs:=all_zero_scan s J n T hn hT
  change iter _ _ t=cfg T scanState (n+1) 1 (tapeWord T a) []∧bitsValue a=n∧t≤4*n at hs
  have hab:n.bits=a:=by simpa [a,show 16+(n-16)=n by omega] using counter_bits (n-16)
  obtain ⟨k,r,he⟩:=first_one a (by rw [hs.2.1];omega)
  have hkJ:k≤J+2:=first_one_bound k J r (by rw [←he,hs.2.1];exact hJ)
  have hal:a.length≤n:=by
    have hl:=counter_len initialDigits (n-16)
    change a.length≤5+(n-16) at hl
    omega
  have hk:k≤n:=by rw [he] at hal;simp at hal;omega
  have hv:=label_correct s n k r hn (hab.trans he)
  refine ⟨t+k+3,k+2,a,by omega,?_,?_⟩
  · have hsq:5*n+3≤(n+2)^2:=by nlinarith
    omega
  · rw [show t+k+3=t+(k+3) by omega,iter_add,hs.1]
    have hl:=label_walk s J (List.replicate n false) T k r hkJ
    dsimp only at hl
    rw [hv] at hl
    simpa [he] using hl

theorem actual_terminal (s J:Nat)(F:Bits)(T:Nat)(hJ:F.length≤2^(J+2))(hT:F.length<T):
    ∃ t h k a,t≤6*(F.length+2) ∧ t≤(F.length+2)^2 ∧
      iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) t=
      cfg T (termState J (D s F)) h k (tapeWord T a) []:=by
  rcases all_or_mismatch F with he|⟨m,hm,ht,hz⟩
  · let n:=F.length
    have hF:F=List.replicate n false:=he
    by_cases hn:n<16
    · have hz:∀i<F.length,F.getD i false=false:=by
        intro i hi
        have hi':i<n:=hi
        rw [hF]
        simp [List.getD_eq_getElem?_getD,List.getElem?_replicate,hi']
      have hp:=prefix_eof s J F T hn hz
      refine ⟨n+2,n+1,0,[],by dsimp [n];omega,?_,?_⟩
      · dsimp [n];nlinarith [F.length]
      · have hv:D s (List.replicate F.length false)=D s F:=congrArg (D s) he.symm
        rw [hv] at hp
        exact hp
    · have hl:=long_terminal s J n T (by omega) hJ hT
      obtain ⟨t,h,a,ht,hq,he'⟩:=hl
      refine ⟨t,n+1,h,a,by dsimp [n] at ht ⊢;omega,hq,?_⟩
      rw [hF]
      exact he'
  · have hv:=mismatch_D s F m hm ht
    by_cases h:m<16
    · refine ⟨m+2,m+1,0,[],by omega,?_,?_⟩
      · nlinarith
      · rw [hv]
        exact prefix_mismatch s J F T m h hm hz ht
    · obtain ⟨he,hl⟩:=long_mismatch s J F T m (by omega) hm hT hz ht
      refine ⟨29+elapsed initialDigits (m-16),m+1,1,counter initialDigits (m-16),by omega,?_,?_⟩
      · have hq:4*F.length≤(F.length+2)^2:=by nlinarith
        omega
      · rw [hv]
        exact he

theorem termState_ge (J:Nat)(v:Bool):q J≤termState J v:=by cases v <;>simp [termState]
theorem termState_yes (J:Nat)(v:Bool):(termState J v=q J)↔v=true:=by cases v <;>simp [termState]

theorem iter_fixed (f:Config→Config)(c:Config)(h:f c=c)(n:Nat):iter f c n=c:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [iter,ih,h]

theorem clocked_native (s J:Nat)(F:Bits)(T:Nat)(hJ:F.length≤2^(J+2))
    (hT:F.length<T)(hclock:6*(F.length+2)≤T∨(F.length+2)^2≤T):
    let z:=iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) T
    q J≤z.state ∧ (z.state=q J↔D s F=true):=by
  dsimp only
  obtain ⟨t,h,k,a,hlin,hsq,he⟩:=actual_terminal s J F T hJ hT
  have ht:t≤T:=by rcases hclock with hh|hh <;>omega
  have hc:iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) T=
      cfg T (termState J (D s F)) h k (tapeWord T a) []:=by
    calc
      _ = iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) (t+(T-t)) := congrArg (iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T)) (by omega)
      _ = _ := by
        rw [iter_add,he]
        exact iter_fixed _ _ (terminal_frozen (show (nativeCode s J).q≤
          (cfg T (termState J (D s F)) h k (tapeWord T a) []).state from termState_ge J _)) _
  rw [hc]
  exact ⟨termState_ge _ _,termState_yes _ _⟩

#print axioms label_correct
#print axioms long_terminal
#print axioms actual_terminal
#print axioms termState_ge
#print axioms termState_yes
#print axioms iter_fixed
#print axioms clocked_native
end
end PaperI.SparseTerminal1073
