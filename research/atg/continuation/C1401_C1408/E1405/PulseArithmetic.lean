import BinaryPulse
/-! Exact finite little-endian binary counter arithmetic underlying the
physical pulse; wrap/overflow is the old width boundary. -/
namespace ATG.PaperII.PulseArithmetic1405
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BinaryPulse1405 (C changed clear exit)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)
open ATG.PaperII.RowPadNative1333 (countCell)
open ATG.PaperII.StatusStrip1308 (put)
set_option linter.unusedSimpArgs false

def cell (bs:Bits) (j:Nat):Nat:=if j=0 then 2 else match bs[j-1]? with | none=>0 | some b=>if b then 2 else 1

theorem cell_lt (bs:Bits) (j:Nat):cell bs j<3:=by
  unfold cell
  split
  · decide
  · split
    · decide
    · split <;> decide

theorem cell_zero (w:Nat):cell (List.replicate w false)=countCell w:=by
  funext j
  by_cases hj:j=0
  · simp [cell,countCell,hj]
  · by_cases hw:j≤w
    · simp [cell,countCell,hj,hw,List.getElem?_replicate,show j-1<w by omega]
    · simp [cell,countCell,hj,hw,List.getElem?_replicate,show ¬j-1<w by omega]

theorem carry_prefix (k:Nat) (tail:Bits) (j:Nat) (hj:j<k):cell (List.replicate k true++tail) (j+1)=2:=by
  have hl:j<(List.replicate k true).length:=by simp;omega
  simp [cell,List.getElem?_append_left hl,List.getElem?_replicate,hj]

theorem marker_next (k:Nat) (tail:Bits):cell (List.replicate k true++false::tail) (k+1)=1:=by
  simp [cell,List.getElem?_append_right (show (List.replicate k true).length≤k by simp)]

theorem sentinel_next (k:Nat):cell (List.replicate k true) (k+1)=0:=by simp [cell,List.getElem?_replicate]

theorem changed_fit (k:Nat) (tail:Bits):changed (cell (List.replicate k true++false::tail)) k false=
    cell (List.replicate k false++true::tail):=by
  funext j
  by_cases hj:j=0
  · subst j;simp [changed,put,clear,cell]
  · by_cases h1:j≤k
    · have jl:j-1<(List.replicate k false).length:=by simp;omega
      have hn:j≠k+1:=by omega
      simp [changed,put,clear,cell,hj,h1,hn,show 0<j by omega,List.getElem?_append_left jl,List.getElem?_replicate,show j-1<k by omega]
    · by_cases h2:j=k+1
      · subst j;simp [changed,put,cell,List.getElem?_append_right (show (List.replicate k false).length≤k by simp)]
      · have hjk:k<j-1:=by omega
        have hlt:(List.replicate k true).length≤j-1:=by simp;omega
        have hlf:(List.replicate k false).length≤j-1:=by simp;omega
        have hsub:j-1-k≠0:=by omega
        simp [changed,put,clear,cell,hj,h1,h2,List.getElem?_append_right hlt,List.getElem?_append_right hlf,hsub,List.getElem?_cons_succ]
        cases h : j-1-k with
        | zero=>contradiction
        | succ n=>simp [h]

theorem changed_wrap (k:Nat):changed (cell (List.replicate k true)) k true=cell (List.replicate k false):=by
  funext j
  by_cases hj:j=0
  · subst j;simp [changed,put,clear,cell]
  · by_cases h1:j≤k
    · have hn:j≠k+1:=by omega
      simp [changed,put,clear,cell,hj,h1,hn,show 0<j by omega,List.getElem?_replicate,show j-1<k by omega]
    · by_cases h2:j=k+1
      · subst j;simp [changed,put,cell,List.getElem?_replicate]
      · simp [changed,put,clear,cell,hj,h1,h2,List.getElem?_replicate,show ¬j-1<k by omega]

theorem fit (mir:Bool) (F:Bits) (T h k:Nat) (tail o:Bits) (hT:k+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (BinaryPulse1405.code mir)) F) (C mir T 0 h 0 (cell (List.replicate k true++false::tail)) o) (2*k+3)=
      C mir T 4 h 0 (cell (List.replicate k false++true::tail)) o:=by
  rw [BinaryPulse1405.run mir false F T h k _ o (cell_lt _) (fun j hj=>carry_prefix k (false::tail) j hj) (marker_next k tail) hT hh,changed_fit]
  rfl

theorem wrap (mir:Bool) (F:Bits) (T h k:Nat) (o:Bits) (hT:k+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (BinaryPulse1405.code mir)) F) (C mir T 0 h 0 (cell (List.replicate k true)) o) (2*k+3)=
      C mir T 5 h 0 (cell (List.replicate k false)) o:=by
  have hc:∀ j<k,cell (List.replicate k true) (j+1)=2:=by intro j hj;simpa using carry_prefix k [] j hj
  rw [BinaryPulse1405.run mir true F T h k _ o (cell_lt _) hc (sentinel_next k) hT hh,changed_wrap]
  rfl

def value (bs:Bits):Nat:=match bs with | []=>0 | b::tail=>(if b then 1 else 0)+2*value tail

theorem value_bound (bs:Bits):value bs<2^bs.length:=by
  induction bs with
  | nil=>decide
  | cons b tail ih=>cases b <;> simp [value,Nat.pow_succ] <;> omega

theorem value_all_true (k:Nat):value (List.replicate k true)+1=2^k:=by
  induction k with
  | zero=>decide
  | succ k ih=>simp [List.replicate_succ,value,Nat.pow_succ];omega

theorem value_all_false (k:Nat):value (List.replicate k false)=0:=by
  induction k with
  | zero=>rfl
  | succ k ih=>simp [List.replicate_succ,value,ih]

theorem fit_value (k:Nat) (tail:Bits):value (List.replicate k false++true::tail)=value (List.replicate k true++false::tail)+1:=by
  induction k with
  | zero=>simp [value];omega
  | succ k ih=>simp [List.replicate_succ,value];omega

/-- Mathematical criterion for the q+3-pulse controller. Each pulse
increments modulo 2^w; crossing the modulus at any previous pulse is
recorded by a persistent overflow flag. -/
def pulseState (w n:Nat):Nat×Bool:=(n%2^w,decide (2^w≤n))

theorem pulse_mode (q:Nat) (hq:0<q): (pulseState (width q) (q+3)).2=RowPadNative1333.widenPad q:=by
  exact (UnaryHalve1349.mode_threshold q hq).symm

theorem decompose (bs:Bits):(∃ k tail,bs=List.replicate k true++false::tail) ∨ bs=List.replicate bs.length true:=by
  induction bs with
  | nil=>exact Or.inr rfl
  | cons b tail ih=>
    cases b
    · exact Or.inl ⟨0,tail,rfl⟩
    · rcases ih with ⟨k,t,h⟩|h
      · exact Or.inl ⟨k+1,t,by rw [h,List.replicate_succ];rfl⟩
      · right
        rw [List.length_cons,List.replicate_succ]
        exact congrArg (List.cons true) h

def advance (w:Nat) (p:Nat×Bool):Nat×Bool:=
  (if p.1+1=2^w then 0 else p.1+1,p.2 || decide (p.1+1=2^w))

theorem advance_state (w n:Nat) (hw:0<w):advance w (pulseState w n)=pulseState w (n+1):=by
  let M:=2^w
  have hM:1<M:=Nat.one_lt_two_pow (by omega)
  have hr:n%M<M:=Nat.mod_lt _ (by omega)
  have hm:(n+1)%M=(n%M+1)%M:=by rw [Nat.add_mod];simp [Nat.mod_eq_of_lt hM]
  change ((if n%M+1=M then 0 else n%M+1),decide (M≤n) || decide (n%M+1=M))=((n+1)%M,decide (M≤n+1))
  rw [hm]
  by_cases h:n%M+1=M
  · simp [h]
    by_cases hn:M≤n
    · omega
    · have hn':n<M:=by omega
      rw [Nat.mod_eq_of_lt hn'] at h
      omega
  · have hh:n%M+1<M:=by omega
    simp [h,Nat.mod_eq_of_lt hh]
    by_cases hn:M≤n
    · omega
    · have hn':n<M:=by omega
      rw [Nat.mod_eq_of_lt hn'] at hh
      omega

def pulses (w:Nat):Nat→Nat×Bool
  | 0=>(0,false)
  | n+1=>advance w (pulses w n)

theorem pulses_exact (w n:Nat) (hw:0<w):pulses w n=pulseState w n:=by
  induction n with
  | zero=>simp [pulses,pulseState,show ¬2^w≤0 by have h:=Nat.two_pow_pos w;omega]
  | succ n ih=>rw [pulses,ih,advance_state w n hw]

theorem exact_mode (q:Nat) (hq:0<q):(pulses (width q) (q+3)).2=RowPadNative1333.widenPad q:=by
  rw [pulses_exact _ _ (by unfold width;omega),pulse_mode q hq]

def controlFit (mir:Bool) (T h k:Nat) (F tail o:Bits):Bool:=decide (iterate (step .search (some (BinaryPulse1405.code mir)) F) (C mir T 0 h 0 (cell (List.replicate k true++false::tail)) o) (2*k+3)=C mir T 4 h 0 (cell (List.replicate k false++true::tail)) o)
def controlWrap (mir:Bool) (T h k:Nat) (F o:Bits):Bool:=decide (iterate (step .search (some (BinaryPulse1405.code mir)) F) (C mir T 0 h 0 (cell (List.replicate k true)) o) (2*k+3)=C mir T 5 h 0 (cell (List.replicate k false)) o)
example:controlFit false 4 0 0 [] [false,true] [true]=true:=by native_decide
example:controlFit true 4 1 2 [false] [true,false] [false]=true:=by native_decide
example:controlFit false 8 2 5 [true,false] [true] []=true:=by native_decide
example:controlFit true 8 2 5 [true,false] [true] []=true:=by native_decide
example:controlWrap false 2 0 1 [] []=true:=by native_decide
example:controlWrap true 2 1 1 [true] [true]=true:=by native_decide
example:controlWrap false 8 2 7 [true,false] [false]=true:=by native_decide
example:controlWrap true 8 2 7 [true,false] [false]=true:=by native_decide
#print axioms exact_mode
#print axioms cell_zero
#print axioms fit
#print axioms wrap
#print axioms fit_value
#print axioms pulse_mode
end ATG.PaperII.PulseArithmetic1405
