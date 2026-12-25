import PaperISparseLongScan1072

namespace PaperI.SparseMismatch1073
open PaperI.Native PaperI.SparseCounterCode1072 PaperI.SparseCounterCarry1072
open PaperI.SparseCounterInit1072 PaperI.SparseAmortization1072 PaperI.SparseEnumeration1072
open PaperI.NativeSATTape
open ATG.PaperII.PCMCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 1200000

theorem true_input_symbol (F:Bits)(i:Nat)(hi:i<F.length)(hz:F.getD i false=true):
    inputSymbol F (i+1)=2:=by
  have he:F[i]?.getD false=true:=by simpa only [List.getD_eq_getElem?_getD] using hz
  simp [inputSymbol,show i+1≤F.length by omega,hz,he,bitNat]

theorem prefix_eof (s J:Nat)(F:Bits)(T:Nat)(hn:F.length<16)
    (hz:∀ i<F.length,F.getD i false=false):
    iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) (F.length+2)=
      cfg T (termState J (D s (List.replicate F.length false))) (F.length+1) 0 (tapeWord T []) []:=by
  rw [show F.length+2=1+(F.length+1) by omega,iter_add]
  have h0:iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) 1=
      cfg T 1 1 0 (tapeWord T []) []:=by simpa [iter] using start s J F T
  rw [h0,iter_add,prefix_scan s J F T F.length (by omega) le_rfl hz]
  have h:=tick s J F T (F.length+1) (F.length+1) 0 [] (by unfold q;omega)
  rw [input_at_end,tape_origin] at h
  have ha:(spec s J).action (F.length+1) 3 0=
      ⟨termState J (D s (List.replicate F.length false)),1,0,1,0⟩:=by
    change capAction J (rawAction s J (F.length+1) 3 0)=_
    simp only [rawAction,show F.length+1≠0 by omega,show F.length+1≤16 by omega,
      if_false,if_true,acceptFor,show F.length+1-1=F.length by omega]
    apply cap_exact <;>simp [termState] <;>split <;>omega
  rw [ha] at h
  simpa [iter,moveInput,moveHead,appendAction,set_same,tapeWord] using h

theorem prefix_mismatch (s J:Nat)(F:Bits)(T m:Nat)(hm:m<16)(hF:m<F.length)
    (hz:∀ i<m,F.getD i false=false)(ht:F.getD m false=true):
    iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) (m+2)=
      cfg T (q J+1) (m+1) 0 (tapeWord T []) []:=by
  rw [show m+2=1+(m+1) by omega,iter_add]
  have h0:iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) 1=
      cfg T 1 1 0 (tapeWord T []) []:=by simpa [iter] using start s J F T
  rw [h0,iter_add,prefix_scan s J F T m (by omega) (by omega) hz]
  have h:=tick s J F T (m+1) (m+1) 0 [] (by unfold q;omega)
  rw [true_input_symbol F m hF ht,tape_origin] at h
  have ha:(spec s J).action (m+1) 2 0=⟨q J+1,1,0,1,0⟩:=by
    change capAction J (rawAction s J (m+1) 2 0)=_
    simp [rawAction,show m+1≠0 by omega,show m+1≤16 by omega,reject,capAction]
  rw [ha] at h
  simpa [iter,moveInput,moveHead,Nat.min_eq_right (show m+1≤F.length+1 by omega),appendAction,set_same,tapeWord] using h

theorem scan_bad_bit (s J:Nat)(F:Bits)(T m:Nat)(a:Bits)(hF:m<F.length)(ht:F.getD m false=true):
    step .search (some (nativeCode s J)) F (cfg T scanState (m+1) 1 (tapeWord T a) [])=
      cfg T (q J+1) (m+1) 1 (tapeWord T a) []:=by
  have h:=tick s J F T scanState (m+1) 1 a (by unfold q scanState;omega)
  rw [true_input_symbol F m hF ht] at h
  have hw:(tapeWord T a).getD 1 0≤2:=by have hg:=tape_good T a 1;omega
  have ha:(spec s J).action scanState 2 ((tapeWord T a).getD 1 0)=
      ⟨q J+1,1,(tapeWord T a).getD 1 0,1,0⟩:=by
    change capAction J (rawAction s J scanState 2 _)=_
    have hw':(tapeWord T a)[1]?.getD 0≤2:=by simpa only [List.getD_eq_getElem?_getD] using hw
    simp [rawAction,scanState,reject,capAction,hw']
  rw [ha] at h
  simpa [moveInput,moveHead,Nat.min_eq_right (show m+1≤F.length+1 by omega),appendAction,set_same] using h

theorem long_mismatch (s J:Nat)(F:Bits)(T m:Nat)
    (hm:16≤m)(hF:m<F.length)(hT:F.length<T)
    (hz:∀ i<m,F.getD i false=false)(ht:F.getD m false=true):
    let t:=29+elapsed initialDigits (m-16)
    let a:=counter initialDigits (m-16)
    iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) t=
        cfg T (q J+1) (m+1) 1 (tapeWord T a) [] ∧ t≤4*F.length:=by
  dsimp only
  have h0:=initialized s J F T (by omega) (by omega) (fun i hi=>hz i (by omega))
  have he:=scan_many s J F T 16 (m-16) initialDigits (by omega)
    (by change 5+(m-16)<T;omega) (fun i _ hi=>hz i (by omega))
  refine ⟨?_,?_⟩
  · rw [show 29+elapsed initialDigits (m-16)=28+elapsed initialDigits (m-16)+1 by omega,
      iter_add,iter_add,h0,he,show 16+(m-16)+1=m+1 by omega]
    simpa [iter] using scan_bad_bit s J F T m (counter initialDigits (m-16)) hF ht
  · have hb:=elapsed_linear initialDigits (m-16)
    rw [initial_ones] at hb
    omega

theorem all_or_mismatch (F:Bits):
    F=List.replicate F.length false ∨ ∃ m<F.length,F.getD m false=true∧∀i<m,F.getD i false=false:=by
  induction F with
  | nil=>exact Or.inl rfl
  | cons b F ih=>
    cases b with
    | true=>exact Or.inr ⟨0,by simp,rfl,by omega⟩
    | false=>
      rcases ih with h|⟨m,hm,ht,hz⟩
      · left
        rw [List.length_cons,List.replicate_succ,←h]
      · right
        refine ⟨m+1,by simp;omega,?_,?_⟩
        · simpa using ht
        · intro i hi
          cases i with
          | zero=>rfl
          | succ j=>simpa using hz j (by omega)

theorem mismatch_D (s:Nat)(F:Bits)(m:Nat)(hF:m<F.length)(ht:F.getD m false=true):D s F=false:=by
  unfold D
  have h:distinguished F≠true:=by
    intro h
    obtain ⟨j,hj,he⟩:=(distinguished_iff _).mp h
    rw [he] at ht hF
    have hsmall:m<2^(j+2):=by simpa [sparseWord] using hF
    simp [sparseWord,List.getD_eq_getElem?_getD,List.getElem?_replicate,hsmall] at ht
  cases hh:distinguished F <;>simp_all

#print axioms true_input_symbol
#print axioms prefix_eof
#print axioms prefix_mismatch
#print axioms scan_bad_bit
#print axioms long_mismatch
#print axioms all_or_mismatch
#print axioms mismatch_D
end
end PaperI.SparseMismatch1073
