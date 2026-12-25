import PaperIIPCMOrdinalCode
set_option maxHeartbeats 1000000
set_option maxRecDepth 8000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMOrdinalCarry
open PaperI.Native PaperI.NativeSATTape PaperI.NativeSATCarry
open PCMCounter (cfg code)
open PCMOrdinalCode
open PCMRight (set_same)
open PCMCutoff (iter)

theorem carryTrue (F : Bits) (T h : Nat) (pre rest : Bits) (hh:h≤F.length+1) :
    step .search (some (code spec)) F (cfg T 3 h (pre.length+1) (tapeWord T (pre++true::rest)) [])=
      cfg T 3 h (pre.length+2) (tapeWord T ((pre++[false])++rest)) [] := by
  have he:=rawStep F T 3 h (pre.length+1) (tapeWord T (pre++true::rest)) [] (by decide) (tape_good _ _ _)
  rw [tape_read_append] at he
  have hs:=tape_set_append T pre rest true false
  change (tapeWord T (pre++true::rest)).set (pre.length+1) 1=_ at hs
  simpa [action,digit,bitNat,moveInput,moveHead,Nat.min_eq_right hh,appendAction,hs,List.append_assoc,Nat.add_assoc] using he

theorem carryFalse (F : Bits) (T h : Nat) (pre rest : Bits) (hh:h≤F.length+1) :
    step .search (some (code spec)) F (cfg T 3 h (pre.length+1) (tapeWord T (pre++false::rest)) [])=
      cfg T 4 h pre.length (tapeWord T (pre++true::rest)) [] := by
  have he:=rawStep F T 3 h (pre.length+1) (tapeWord T (pre++false::rest)) [] (by decide) (tape_good _ _ _)
  rw [tape_read_append] at he
  have hs:=tape_set_append T pre rest false true
  change (tapeWord T (pre++false::rest)).set (pre.length+1) 2=_ at hs
  simpa [action,digit,bitNat,moveInput,moveHead,Nat.min_eq_right hh,appendAction,hs] using he

theorem carryEnd (F : Bits) (T h : Nat) (pre : Bits) (hh:h≤F.length+1) (hT:pre.length<T) :
    step .search (some (code spec)) F (cfg T 3 h (pre.length+1) (tapeWord T pre) [])=
      cfg T 4 h pre.length (tapeWord T (pre++[true])) [] := by
  have he:=rawStep F T 3 h (pre.length+1) (tapeWord T pre) [] (by decide) (tape_good _ _ _)
  have hz:=tape_end T pre pre.length le_rfl
  rw [hz] at he
  have hs:=PCMVerifyLoadCode.tape_set_bit T pre true hT
  change (tapeWord T pre).set (pre.length+1) 2=_ at hs
  simpa [action,moveInput,moveHead,Nat.min_eq_right hh,appendAction,hs] using he

/-- The real carry sweeps true digits and updates only actual trit cells;
unlike the exhaustive SAT counter, it extends by one when needed. -/
theorem carryRun (F : Bits) (T h : Nat) (pre a : Bits) (hh:h≤F.length+1)
    (hT:pre.length+a.length<T) :
    ∃ t k,t≤a.length+1 ∧ k≤pre.length+a.length ∧
      run F (cfg T 3 h (pre.length+1) (tapeWord T (pre++a)) []) t=
      cfg T 4 h k (tapeWord T (pre++bump a)) [] := by
  induction a generalizing pre with
  | nil=>
    refine ⟨1,pre.length,by simp,by simp,?_⟩
    simpa [run,iter,bump] using carryEnd F T h pre hh (by simpa using hT)
  | cons b rest ih=>
    cases b with
    | false=>
      refine ⟨1,pre.length,by simp,by simp,?_⟩
      simpa [run,iter,bump] using carryFalse F T h pre rest hh
    | true=>
      obtain ⟨t,k,ht,hk,hr⟩:=ih (pre++[false]) (by simp at *;omega)
      refine ⟨1+t,k,by simp at *;omega,by simp at *;omega,?_⟩
      rw [run_add]
      have he:run F (cfg T 3 h (pre.length+1) (tapeWord T (pre++true::rest)) []) 1=
          cfg T 3 h ((pre++[false]).length+1) (tapeWord T ((pre++[false])++rest)) []:=by
        simpa [run,iter,Nat.add_assoc] using carryTrue F T h pre rest hh
      rw [he,hr]
      simp [bump,List.append_assoc]

theorem rewindStep (F : Bits) (T h k : Nat) (a : Bits) (hh:h≤F.length+1)
    (hk:0<k) (hka:k≤a.length) :
    step .search (some (code spec)) F (cfg T 4 h k (tapeWord T a) [])=
      cfg T 4 h (k-1) (tapeWord T a) [] := by
  have h:=rawStep F T 4 h k (tapeWord T a) [] (by decide) (tape_good _ _ _)
  have hp:=tape_positive T a k hk hka
  have hn:(tapeWord T a).getD k 0≠0:=by omega
  have hn':(tapeWord T a)[k]?.getD 0≠0:=by simpa only [List.getD_eq_getElem?_getD] using hn
  simpa [action,hn,hn',moveInput,moveHead,Nat.min_eq_right hh,appendAction,set_same] using h

theorem rewindRun (F : Bits) (T h k : Nat) (a : Bits) (hh:h≤F.length)
    (hka:k≤a.length) :
    run F (cfg T 4 h k (tapeWord T a) []) (k+1)=
      cfg T 2 (h+1) 0 (tapeWord T a) [] := by
  induction k with
  | zero=>
    have he:=rawStep F T 4 h 0 (tapeWord T a) [] (by decide) (tape_good _ _ _)
    rw [tape_origin] at he
    simpa [run,iter,action,tapeWord,moveInput,moveHead,appendAction,Nat.min_eq_right (show h+1≤F.length+1 by omega)] using he
  | succ k ih=>
    rw [show k+1+1=1+(k+1) by omega,run_add]
    have he:=rewindStep F T h (k+1) a (by omega) (by omega) hka
    have he':run F (cfg T 4 h (k+1) (tapeWord T a) []) 1=
      cfg T 4 h k (tapeWord T a) []:=by simpa [run,iter] using he
    rw [he']
    exact ih (by omega)

theorem counterStep (F : Bits) (T h : Nat) (a : Bits)
    (hh:0<h) (hh':h≤F.length) (hT:a.length<T) :
    ∃ t≤2*a.length+4,run F (cfg T 2 h 0 (tapeWord T a) []) t=
      cfg T 2 (h+1) 0 (tapeWord T (bump a)) [] := by
  have he:=rawStep F T 2 h 0 (tapeWord T a) [] (by decide) (tape_good _ _ _)
  have hn:inputSymbol F h≠3:=by
    unfold inputSymbol
    rw [if_neg (by omega),if_pos hh']
    have hb:bitNat (F.getD (h-1) false)≤1:=by cases F.getD (h-1) false <;> decide
    omega
  have h0:run F (cfg T 2 h 0 (tapeWord T a) []) 1=cfg T 3 h 1 (tapeWord T a) []:=by
    simpa [run,iter,action,hn,tape_origin,tapeWord,moveInput,moveHead,appendAction,Nat.min_eq_right (show h≤F.length+1 by omega)] using he
  obtain ⟨u,k,hu,hk,hr⟩:=carryRun F T h [] a (by omega) (by simpa using hT)
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hk hr
  have hab:=bump_length a
  refine ⟨1+(u+(k+1)),by omega,?_⟩
  rw [run_add,h0,run_add,hr,rewindRun F T h k (bump a) hh' (by omega)]

#print axioms carryRun
#print axioms rewindRun
#print axioms counterStep
end ATG.PaperII.PCMOrdinalCarry
