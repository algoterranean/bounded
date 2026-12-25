import PaperISparseCounterCarry1072
import BinaryPVCut

/-! Exact amortized count of native increments. The potential is the
number of one digits. The actual increment theorem costs exactly
2*trail+2, giving a fixed linear bound independent of the label chain. -/
namespace PaperI.SparseAmortization1072
open PaperI.Native PaperI.NativeSATEnumeration PaperI.NativeSATTape
open PaperI.SparseCounterCode1072 PaperI.SparseCounterCarry1072
open ATG.PaperII.PCMCounter
open ATG.PaperII.PCMCutoff (iter iter_add)
open ATG.BinaryPVCut
noncomputable section
set_option maxHeartbeats 1200000

def ones : Bits→Nat
  | []=>0
  | b::a=>bitNat b+ones a

theorem ones_grow (a:Bits):ones (grow a)+trail a=ones a+1:=by
  induction a with
  | nil=>rfl
  | cons b a ih=>cases b <;>simp [ones,grow,trail,bitNat] <;>omega

def counter (a:Bits):Nat→Bits
  | 0=>a
  | m+1=>grow (counter a m)

def elapsed (a:Bits):Nat→Nat
  | 0=>0
  | m+1=>elapsed a m+2*trail (counter a m)+2

theorem counter_value (a:Bits)(m:Nat):bitsValue (counter a m)=bitsValue a+m:=by
  induction m with
  | zero=>rfl
  | succ m ih=>rw [counter,grow_value,ih];omega

theorem counter_len (a:Bits)(m:Nat):(counter a m).length≤a.length+m:=by
  induction m with
  | zero=>simp [counter]
  | succ m ih=>exact (grow_len _).trans (by omega)

theorem elapsed_potential (a:Bits)(m:Nat):
    elapsed a m+2*ones (counter a m)=4*m+2*ones a:=by
  induction m with
  | zero=>simp [elapsed,counter]
  | succ m ih=>
    rw [elapsed,counter]
    have h:=ones_grow (counter a m)
    omega

theorem elapsed_linear (a:Bits)(m:Nat):elapsed a m≤4*m+2*ones a:=by
  have h:=elapsed_potential a m;omega

theorem elapsed_add (a:Bits)(m:Nat):elapsed a (m+1)=elapsed a m+(2*trail (counter a m)+2):=by
  rw [elapsed];omega

def initialDigits:Bits:=[false,false,false,false,true]
theorem initial_value:bitsValue initialDigits=16:=rfl
theorem initial_ones:ones initialDigits=1:=rfl

theorem false_input_symbol (F:Bits)(i:Nat)(hi:i<F.length)(hz:F.getD i false=false):
    inputSymbol F (i+1)=1:=by
  have he:F[i]?.getD false=false:=by simpa only [List.getD_eq_getElem?_getD] using hz
  simp [inputSymbol,show i+1≤F.length by omega,hz,he,bitNat]

/-- Actual repeated scanning after the initialized counter.
There is one real input advance per exact native increment. -/
theorem scan_many (s J:Nat)(F:Bits)(T p m:Nat)(a:Bits)
    (hF:p+m≤F.length)(ht:a.length+m<T)
    (hz:∀ i,p ≤ i → i < p+m → F.getD i false=false):
    iter (step .search (some (nativeCode s J)) F)
      (cfg T scanState (p+1) 1 (tapeWord T a) []) (elapsed a m)=
      cfg T scanState (p+m+1) 1 (tapeWord T (counter a m)) []:=by
  induction m with
  | zero=>rfl
  | succ m ih=>
    rw [elapsed_add,iter_add,ih (by omega) (by omega) (fun i hi hj=>hz i hi (by omega))]
    have hsym:=false_input_symbol F (p+m) (by omega) (hz _ (by omega) (by omega))
    have hb:=counter_len a m
    simpa [counter,Nat.add_assoc] using scan_increment s J F T (p+m+1) (counter a m) hsym (by omega) (by omega)

#print axioms ones_grow
#print axioms counter_value
#print axioms counter_len
#print axioms elapsed_potential
#print axioms elapsed_linear
#print axioms elapsed_add
#print axioms initial_value
#print axioms initial_ones
#print axioms false_input_symbol
#print axioms scan_many
end
end PaperI.SparseAmortization1072
