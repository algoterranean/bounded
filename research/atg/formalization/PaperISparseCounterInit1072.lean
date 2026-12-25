import PaperISparseAmortization1072

/-! Actual fixed-prefix and literal binary-16 initialization of the
Rev941 sparse native decider, before its variable length increment. -/
namespace PaperI.SparseCounterInit1072
open PaperI.Native PaperI.SparseCounterCode1072 PaperI.SparseCounterCarry1072 PaperI.SparseAmortization1072
open PaperI.NativeSATTape PaperI.NativeSATInit
open ATG.PaperII.PCMCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 1200000

theorem start (s J:Nat)(F:Bits)(T:Nat):
    step .search (some (nativeCode s J)) F (initial .search (some (nativeCode s J)) T)=
      cfg T 1 1 0 (tapeWord T []) []:=by
  have hh:initial .search (some (nativeCode s J)) T=cfg T 0 0 0 (List.replicate (T+1) 0) []:=initial_cfg (spec s J) T
  rw [hh]
  have h:=tick s J F T 0 0 0 [] (by unfold q;omega)
  simpa [nativeCode,tapeWord,rawAction,spec,capAction,q,inputSymbol,moveInput,moveHead,
    appendAction,List.replicate_succ,set_same] using h

theorem prefix_step (s J:Nat)(F:Bits)(T m:Nat)(hm:m<16)(hF:m<F.length)(hz:F.getD m false=false):
    step .search (some (nativeCode s J)) F (cfg T (m+1) (m+1) 0 (tapeWord T []) [])=
      cfg T (m+2) (m+2) 0 (tapeWord T []) []:=by
  have h:=tick s J F T (m+1) (m+1) 0 [] (by unfold q;omega)
  rw [false_input_symbol F m hF hz,tape_origin] at h
  have hn:m+1≠0:=by omega
  have h16:m+1≤16:=by omega
  have hq:m+2≤q J+1:=by unfold q;omega
  simpa [spec,capAction,rawAction,hn,h16,hq,moveInput,moveHead,Nat.min_eq_right (show m+2≤F.length+1 by omega),
    appendAction,tapeWord,set_same] using h

theorem prefix_scan (s J:Nat)(F:Bits)(T m:Nat)(hm:m≤16)(hF:m≤F.length)(hz:∀ i<m,F.getD i false=false):
    iter (step .search (some (nativeCode s J)) F) (cfg T 1 1 0 (tapeWord T []) []) m=
      cfg T (m+1) (m+1) 0 (tapeWord T []) []:=by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [iter_add,ih (by omega) (by omega) (fun i hi=>hz i (by omega))]
    simpa [iter] using prefix_step s J F T m (by omega) (by omega) (hz m (by omega))

theorem init_start (s J:Nat)(F:Bits)(T:Nat)(hF:16≤F.length):
    step .search (some (nativeCode s J)) F (cfg T 17 17 0 (tapeWord T []) [])=
      cfg T 18 17 1 (tapeWord T []) []:=by
  have h:=tick s J F T 17 17 0 [] (by unfold q;omega)
  rw [tape_origin] at h
  simpa [spec,capAction,rawAction,q,moveInput,moveHead,Nat.min_eq_right (show 17≤F.length+1 by omega),
    appendAction,tapeWord,set_same] using h

theorem init_false (s J:Nat)(F:Bits)(T m:Nat)(hF:16≤F.length)(hm:m<4)(ht:m<T):
    step .search (some (nativeCode s J)) F
      (cfg T (18+m) 17 (m+1) (tapeWord T (List.replicate m false)) [])=
      cfg T (19+m) 17 (m+2) (tapeWord T (List.replicate (m+1) false)) []:=by
  have h:=tick s J F T (18+m) 17 (m+1) (List.replicate m false) (by unfold q;omega)
  have hz:=tape_end T (List.replicate m false) m (by simp)
  rw [hz] at h
  have hs:=tape_set_extend T (List.replicate m false) (by simpa using ht)
  simp only [List.length_replicate] at hs
  have hn0:18+m≠0:=by omega
  have hn16:¬18+m≤16:=by omega
  have hn17:18+m≠17:=by omega
  have hn22:18+m<22:=by omega
  have hq:18+m+1≤q J+1:=by unfold q;omega
  have ha:(spec s J).action (18+m) (inputSymbol F 17) 0=⟨19+m,1,1,2,0⟩:=by
    change capAction J (rawAction s J (18+m) (inputSymbol F 17) 0)=_
    unfold rawAction
    rw [if_neg hn0,if_neg hn16,if_neg hn17,if_pos hn22,show 18+m+1=19+m by omega]
    apply cap_exact
    all_goals simp [q] <;> omega
  rw [ha] at h
  simpa [moveInput,moveHead,Nat.min_eq_right (show 17≤F.length+1 by omega),appendAction,hs,
    List.replicate_succ',Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using h

theorem init_four (s J:Nat)(F:Bits)(T:Nat)(hF:16≤F.length)(ht:4<T):
    iter (step .search (some (nativeCode s J)) F)
      (cfg T 18 17 1 (tapeWord T []) []) 4=
      cfg T 22 17 5 (tapeWord T (List.replicate 4 false)) []:=by
  have h0:∀ m≤4,iter (step .search (some (nativeCode s J)) F)
      (cfg T 18 17 1 (tapeWord T []) []) m=
      cfg T (18+m) 17 (m+1) (tapeWord T (List.replicate m false)) []:=by
    intro m hm
    induction m with
    | zero=>rfl
    | succ m ih=>
      rw [iter_add,ih (by omega)]
      simpa [iter,Nat.add_comm,Nat.add_assoc,Nat.add_left_comm] using init_false s J F T m hF (by omega) (by omega)
  exact h0 4 le_rfl

theorem init_true (s J:Nat)(F:Bits)(T:Nat)(hF:16≤F.length)(ht:4<T):
    step .search (some (nativeCode s J)) F (cfg T 22 17 5 (tapeWord T (List.replicate 4 false)) [])=
      cfg T 24 17 4 (tapeWord T initialDigits) []:=by
  have h:=tick s J F T 22 17 5 (List.replicate 4 false) (by unfold q;omega)
  have hz:=tape_end T (List.replicate 4 false) 4 (by simp)
  rw [hz] at h
  have hs:=tape_extend_true T (List.replicate 4 false) (by simpa using ht)
  change (tapeWord T (List.replicate 4 false)).set 5 2=tapeWord T initialDigits at hs
  have ha:(spec s J).action 22 (inputSymbol F 17) 0=⟨24,1,2,0,0⟩:=by simp [spec,capAction,rawAction,q]
  rw [ha] at h
  change step _ _ _ _=cfg T 24 _ _ ((tapeWord T (List.replicate 4 false)).set 5 2) _ at h
  rw [hs] at h
  simpa [moveInput,moveHead,Nat.min_eq_right (show 17≤F.length+1 by omega),appendAction] using h

theorem init_rewind (s J:Nat)(F:Bits)(T k:Nat)(hF:16≤F.length)(hk:0<k)(hka:k ≤ initialDigits.length):
    step .search (some (nativeCode s J)) F (cfg T 24 17 k (tapeWord T initialDigits) [])=
      cfg T 24 17 (k-1) (tapeWord T initialDigits) []:=by
  have h:=tick s J F T 24 17 k initialDigits (by unfold q;omega)
  have hg:=tape_good T initialDigits k
  have hn:(tapeWord T initialDigits).getD k 0≠0:=Nat.ne_of_gt (tape_positive T initialDigits k hk hka)
  have hn':(tapeWord T initialDigits)[k]?.getD 0≠0:=by simpa only [List.getD_eq_getElem?_getD] using hn
  have hle:(tapeWord T initialDigits).getD k 0≤2:=by omega
  have hle':(tapeWord T initialDigits)[k]?.getD 0≤2:=by simpa only [List.getD_eq_getElem?_getD] using hle
  simpa [spec,capAction,rawAction,q,hn,hn',hle,hle',moveInput,moveHead,Nat.min_eq_right (show 17≤F.length+1 by omega),
    appendAction,set_same] using h

theorem init_rewind_four (s J:Nat)(F:Bits)(T:Nat)(hF:16≤F.length):
    iter (step .search (some (nativeCode s J)) F)
      (cfg T 24 17 4 (tapeWord T initialDigits) []) 4=cfg T 24 17 0 (tapeWord T initialDigits) []:=by
  have h:∀ k≤4,iter (step .search (some (nativeCode s J)) F)
      (cfg T 24 17 k (tapeWord T initialDigits) []) k=cfg T 24 17 0 (tapeWord T initialDigits) []:=by
    intro k hk
    induction k with
    | zero=>rfl
    | succ k ih=>
      rw [show k+1=1+k by omega,iter_add]
      have he:iter (step .search (some (nativeCode s J)) F) (cfg T 24 17 (k+1) (tapeWord T initialDigits) []) 1=
        cfg T 24 17 k (tapeWord T initialDigits) []:=by
        simpa [iter] using init_rewind s J F T (k+1) hF (by omega) (by change k+1≤5;omega)
      rw [Nat.add_comm 1 k,he];exact ih (by omega)
  exact h 4 le_rfl

theorem init_end (s J:Nat)(F:Bits)(T:Nat)(hF:16≤F.length):
    step .search (some (nativeCode s J)) F (cfg T 24 17 0 (tapeWord T initialDigits) [])=
      cfg T scanState 17 1 (tapeWord T initialDigits) []:=by
  have h:=tick s J F T 24 17 0 initialDigits (by unfold q;omega)
  rw [tape_origin] at h
  simpa [spec,capAction,rawAction,q,scanState,moveInput,moveHead,
    Nat.min_eq_right (show 17≤F.length+1 by omega),appendAction,set_same,tapeWord] using h

theorem initialized (s J:Nat)(F:Bits)(T:Nat)(hF:16≤F.length)(ht:4<T)(hz:∀ i<16,F.getD i false=false):
    iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) 28=
      cfg T scanState 17 1 (tapeWord T initialDigits) []:=by
  rw [show (28:Nat)=1+(16+(1+(4+(1+(4+1))))) by decide,iter_add]
  have h1:iter (step .search (some (nativeCode s J)) F) (initial .search (some (nativeCode s J)) T) 1=
      cfg T 1 1 0 (tapeWord T []) []:=by simpa [iter] using start s J F T
  rw [h1,iter_add,prefix_scan s J F T 16 le_rfl hF hz]
  rw [iter_add]
  have h2:iter (step .search (some (nativeCode s J)) F) (cfg T 17 17 0 (tapeWord T []) []) 1=
      cfg T 18 17 1 (tapeWord T []) []:=by simpa [iter] using init_start s J F T hF
  rw [h2,iter_add,init_four s J F T hF ht,iter_add]
  have h3:iter (step .search (some (nativeCode s J)) F) (cfg T 22 17 5 (tapeWord T (List.replicate 4 false)) []) 1=
      cfg T 24 17 4 (tapeWord T initialDigits) []:=by simpa [iter] using init_true s J F T hF ht
  rw [h3,iter_add,init_rewind_four s J F T hF]
  simpa [iter] using init_end s J F T hF

#print axioms start
#print axioms prefix_step
#print axioms prefix_scan
#print axioms init_start
#print axioms init_false
#print axioms init_four
#print axioms init_true
#print axioms init_rewind
#print axioms init_rewind_four
#print axioms init_end
#print axioms initialized
end
end PaperI.SparseCounterInit1072
