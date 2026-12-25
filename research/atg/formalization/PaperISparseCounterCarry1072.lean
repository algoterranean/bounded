import PaperISparseCounterCode1072
import PaperINativeSATEnumeration

/-! Physical growable little-endian increment on the actual sparse
native table. Exactly one carry and rewind cost per traversed digit,
with the real blank origin and actual extension at the first blank. -/
namespace PaperI.SparseCounterCarry1072
open PaperI.Native PaperI.SparseCounterCode1072
open PaperI.NativeSATTape PaperI.NativeSATCarry PaperI.NativeSATEnumeration
open ATG.PaperII.PCMCounter
open ATG.PaperII.PCMRight (set_same)
open ATG.PaperII.PCMCutoff (iter iter_add)
noncomputable section
set_option maxHeartbeats 1300000

def grow : Bits→Bits
  | []=>[true]
  | false::a=>true::a
  | true::a=>false::grow a

def trail : Bits→Nat
  | []=>0
  | false::_=>0
  | true::a=>trail a+1

theorem grow_value (a:Bits):bitsValue (grow a)=bitsValue a+1:=by
  induction a with
  | nil=>rfl
  | cons b a ih=>cases b <;>simp [grow,bitsValue,bitNat,ih] <;>omega
theorem grow_len (a:Bits):(grow a).length≤a.length+1:=by
  induction a with
  | nil=>decide
  | cons b a ih=>cases b <;>simp [grow] <;>omega
theorem trail_le (a:Bits):trail a≤a.length:=by
  induction a with
  | nil=>rfl
  | cons b a ih=>cases b <;>simp [trail] <;>omega
theorem trail_grow (a:Bits):trail a<(grow a).length:=by
  induction a with
  | nil=>decide
  | cons b a ih=>cases b <;>simp [trail,grow] <;>omega

theorem tape_extend_true (T:Nat)(a:Bits)(h:a.length<T):
    (tapeWord T a).set (a.length+1) 2=tapeWord T (a++[true]) := by
  unfold tapeWord
  simp only [List.set_cons_succ,List.map_append,List.map_cons,List.map_nil,List.length_append,List.length_singleton]
  rw [List.set_append_right _ _ (by simp),List.length_map,Nat.sub_self]
  have he:T-a.length=(T-(a.length+1))+1:=by omega
  rw [he,List.replicate_succ,List.set_cons_zero,List.append_assoc]
  rfl

theorem carry_true (s J:Nat)(F:Bits)(T h:Nat)(pre rest:Bits)(hh:h≤F.length+1):
    step .search (some (nativeCode s J)) F (cfg T carryState h (pre.length+1) (tapeWord T (pre++true::rest)) [])=
      cfg T carryState h (pre.length+2) (tapeWord T ((pre++[false])++rest)) []:=by
  have he:=tick s J F T carryState h (pre.length+1) (pre++true::rest) (by unfold carryState q;omega)
  rw [carry_action _ _ _ _ (tape_good _ _ _),tape_read_append] at he
  have hs:=tape_set_append T pre rest true false
  change (tapeWord T (pre++true::rest)).set (pre.length+1) 1=_ at hs
  simpa [digit,bitNat,moveInput,moveHead,Nat.min_eq_right hh,hs,List.append_assoc,Nat.add_assoc,appendAction] using he

theorem carry_false (s J:Nat)(F:Bits)(T h:Nat)(pre rest:Bits)(hh:h≤F.length+1):
    step .search (some (nativeCode s J)) F (cfg T carryState h (pre.length+1) (tapeWord T (pre++false::rest)) [])=
      cfg T rewindState h pre.length (tapeWord T (pre++true::rest)) []:=by
  have he:=tick s J F T carryState h (pre.length+1) (pre++false::rest) (by unfold carryState q;omega)
  rw [carry_action _ _ _ _ (tape_good _ _ _),tape_read_append] at he
  have hs:=tape_set_append T pre rest false true
  change (tapeWord T (pre++false::rest)).set (pre.length+1) 2=_ at hs
  simpa [digit,bitNat,moveInput,moveHead,Nat.min_eq_right hh,hs,appendAction] using he

theorem carry_end (s J:Nat)(F:Bits)(T h:Nat)(pre:Bits)(hh:h≤F.length+1)(ht:pre.length<T):
    step .search (some (nativeCode s J)) F (cfg T carryState h (pre.length+1) (tapeWord T pre) [])=
      cfg T rewindState h pre.length (tapeWord T (pre++[true])) []:=by
  have he:=tick s J F T carryState h (pre.length+1) pre (by unfold carryState q;omega)
  rw [carry_action _ _ _ _ (tape_good _ _ _),tape_end T pre pre.length le_rfl] at he
  simpa [moveInput,moveHead,Nat.min_eq_right hh,tape_extend_true T pre ht,appendAction] using he

theorem carryRun (s J:Nat)(F:Bits)(T h:Nat)(pre a:Bits)(hh:h≤F.length+1)(ht:pre.length+a.length<T):
    iter (step .search (some (nativeCode s J)) F)
      (cfg T carryState h (pre.length+1) (tapeWord T (pre++a)) []) (trail a+1)=
      cfg T rewindState h (pre.length+trail a) (tapeWord T (pre++grow a)) []:=by
  induction a generalizing pre with
  | nil=>simpa [iter,trail,grow] using carry_end s J F T h pre hh (by simpa using ht)
  | cons b a ih=>
    cases b with
    | false=>simpa [iter,trail,grow] using carry_false s J F T h pre a hh
    | true=>
      have hstep:iter (step .search (some (nativeCode s J)) F)
        (cfg T carryState h (pre.length+1) (tapeWord T (pre++true::a)) []) 1=
        cfg T carryState h ((pre++[false]).length+1) (tapeWord T ((pre++[false])++a)) []:=by
          simpa [iter,Nat.add_assoc] using carry_true s J F T h pre a hh
      simp only [trail,grow]
      rw [show trail a+1+1=1+(trail a+1) by omega,iter_add,hstep,ih (pre++[false]) (by simp at *;omega)]
      simp [List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm]

theorem rewind_step (s J:Nat)(F:Bits)(T h k:Nat)(a:Bits)(hh:h≤F.length+1)(hk:0<k)(hka:k≤a.length):
    step .search (some (nativeCode s J)) F (cfg T rewindState h k (tapeWord T a) [])=
      cfg T rewindState h (k-1) (tapeWord T a) []:=by
  have he:=tick s J F T rewindState h k a (by unfold rewindState q;omega)
  rw [rewind_action _ _ _ _ (tape_good _ _ _)] at he
  have hp:=tape_positive T a k hk hka
  have hn:(tapeWord T a).getD k 0≠0:=by omega
  have hn' : (tapeWord T a)[k]?.getD 0≠0 := by simpa only [List.getD_eq_getElem?_getD] using hn
  simpa [hn,hn',moveInput,moveHead,Nat.min_eq_right hh,set_same,appendAction] using he

theorem rewind_run (s J:Nat)(F:Bits)(T h k:Nat)(a:Bits)(hh:h≤F.length+1)(hk:k≤a.length):
    iter (step .search (some (nativeCode s J)) F) (cfg T rewindState h k (tapeWord T a) []) k=
      cfg T rewindState h 0 (tapeWord T a) []:=by
  induction k with
  | zero=>rfl
  | succ k ih=>
    rw [show k+1=1+k by omega,iter_add]
    have he:iter (step .search (some (nativeCode s J)) F) (cfg T rewindState h (k+1) (tapeWord T a) []) 1=
        cfg T rewindState h k (tapeWord T a) []:=by
      simpa [iter] using rewind_step s J F T h (k+1) a hh (by omega) hk
    rw [Nat.add_comm 1 k,he];exact ih (by omega)

theorem rewind_end (s J:Nat)(F:Bits)(T h:Nat)(a:Bits)(hh:h<F.length+1):
    step .search (some (nativeCode s J)) F (cfg T rewindState h 0 (tapeWord T a) [])=
      cfg T scanState (h+1) 1 (tapeWord T a) []:=by
  have he:=tick s J F T rewindState h 0 a (by unfold rewindState q;omega)
  rw [rewind_action _ _ _ _ (tape_good _ _ _),tape_origin] at he
  simpa [moveInput,moveHead,Nat.min_eq_right (show h+1≤F.length+1 by omega),set_same,appendAction,tapeWord] using he

theorem scan_carry_same (s J:Nat)(F:Bits)(T h:Nat)(a:Bits)(hi:inputSymbol F h=1):
    step .search (some (nativeCode s J)) F (cfg T scanState h 1 (tapeWord T a) [])=
      step .search (some (nativeCode s J)) F (cfg T carryState h 1 (tapeWord T a) []):=by
  rw [tick s J F T scanState h 1 a (by unfold scanState q;omega),tick s J F T carryState h 1 a (by unfold carryState q;omega)]
  rw [hi,scan_zero _ _ _ (tape_good _ _ _),carry_action _ _ _ _ (tape_good _ _ _)]

/-- The exact elapsed growable increment from scan head to next scan head
is 2*trail(a)+2 native updates. -/
theorem scan_increment (s J:Nat)(F:Bits)(T h:Nat)(a:Bits)(hi:inputSymbol F h=1)(hh:h<F.length+1)(ht:a.length<T):
    iter (step .search (some (nativeCode s J)) F)
      (cfg T scanState h 1 (tapeWord T a) []) (2*trail a+2)=
      cfg T scanState (h+1) 1 (tapeWord T (grow a)) []:=by
  have hc:=carryRun s J F T h [] a (by omega) (by simpa using ht)
  simp only [List.nil_append,List.length_nil,Nat.zero_add] at hc
  have he:iter (step .search (some (nativeCode s J)) F) (cfg T scanState h 1 (tapeWord T a) []) (trail a+1)=
      cfg T rewindState h (trail a) (tapeWord T (grow a)) []:=by
    rw [show trail a+1=1+trail a by omega,iter_add]
    rw [show iter (step .search (some (nativeCode s J)) F) (cfg T scanState h 1 (tapeWord T a) []) 1=
      iter (step .search (some (nativeCode s J)) F) (cfg T carryState h 1 (tapeWord T a) []) 1 from
      by simpa only [iter] using scan_carry_same s J F T h a hi]
    rw [←iter_add,show 1+trail a=trail a+1 by omega,hc]
  rw [show 2*trail a+2=(trail a+1)+(trail a+1) by omega,iter_add,he,iter_add,
    rewind_run s J F T h (trail a) (grow a) (by omega) (trail_grow a).le]
  simpa [iter] using rewind_end s J F T h (grow a) hh

#print axioms grow_value
#print axioms grow_len
#print axioms trail_le
#print axioms trail_grow
#print axioms tape_extend_true
#print axioms carry_true
#print axioms carry_false
#print axioms carry_end
#print axioms carryRun
#print axioms rewind_step
#print axioms rewind_run
#print axioms rewind_end
#print axioms scan_carry_same
#print axioms scan_increment
end
end PaperI.SparseCounterCarry1072
