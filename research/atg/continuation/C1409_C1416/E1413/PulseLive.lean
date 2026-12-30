import PulseArithmetic
/-! Strict pulse live-prefix and total exact word transition. -/
namespace ATG.PaperII.PulseLive1413
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.BinaryPulse1405 (C clear changed mid exit)
open ATG.PaperII.PulseArithmetic1405 (cell value)
open ATG.PaperII.StatusStrip1308 (iterate_add)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate)

theorem state_of (mir:Bool) (T s h p:Nat) (f:Nat→Nat) (o:Bits):(C mir T s h p f o).state=s:=by cases mir <;> rfl

theorem live (mir b:Bool) (F:Bits) (T h k j:Nat) (f:Nat→Nat) (o:Bits) (hf:∀ j,f j<3)
    (hc:∀ j<k,f (j+1)=2) (hk:f (k+1)=if b then 0 else 1) (hT:k+1≤T) (hh:h≤F.length+1) (hj:j<2*k+3):
    (iterate (step .search (some (BinaryPulse1405.code mir)) F) (C mir T 0 h 0 f o) j).state<4:=by
  let G:=step .search (some (BinaryPulse1405.code mir)) F
  have h0:iterate G (C mir T 0 h 0 f o) 1=C mir T 1 h 1 f o:=BinaryPulse1405.start mir F T h f o hf hh
  have h2:iterate G (C mir T 1 h (k+1) (clear f k) o) 1=C mir T (mid b) h k (changed f k b) o:=BinaryPulse1405.resolve mir b F T h k f o hf hk hT hh
  by_cases hz:j=0
  · subst j;rw [iterate,state_of];decide
  · by_cases hp:j≤k+1
    · rw [show j=1+(j-1) by omega,iterate_add,h0,BinaryPulse1405.carry_all mir F T h (j-1) f o hf (fun a ha=>hc a (by omega)) (by omega) hh,state_of]
      decide
    · let u:=j-(1+k+1)
      have hu:u≤k:=by dsimp [u];omega
      rw [show j=(1+k+1)+u by dsimp [u];omega,iterate_add,iterate_add,iterate_add,h0,
        BinaryPulse1405.carry_all mir F T h k f o hf hc hT hh,h2,
        BinaryPulse1405.rewind_all mir b F T h k u (changed f k b) o (BinaryPulse1405.changed_lt f k b hf) hu (by omega) hh,state_of]
      cases b <;> decide

def carryLen (bs:Bits):Nat:=match bs with | true::tail=>carryLen tail+1 | _=>0

def next (bs:Bits):Bits:=match bs with | []=>[] | false::tail=>true::tail | true::tail=>false::next tail

def wraps (bs:Bits):Bool:=bs.all id

theorem next_length (bs:Bits):(next bs).length=bs.length:=by induction bs with | nil=>rfl | cons b tail ih=>cases b <;> simp [next,ih]

theorem carry_bound (bs:Bits):carryLen bs≤bs.length:=by induction bs with | nil=>decide | cons b tail ih=>cases b <;> simp [carryLen] <;> omega

theorem fit_parts (k:Nat) (tail:Bits):carryLen (List.replicate k true++false::tail)=k ∧ next (List.replicate k true++false::tail)=List.replicate k false++true::tail ∧ wraps (List.replicate k true++false::tail)=false:=by
  induction k with
  | zero=>simp [carryLen,next,wraps]
  | succ k ih=>simp [List.replicate_succ,carryLen,next,wraps] at *; exact ih

theorem wrap_parts (k:Nat):carryLen (List.replicate k true)=k ∧ next (List.replicate k true)=List.replicate k false ∧ wraps (List.replicate k true)=true:=by
  induction k with
  | zero=>simp [carryLen,next,wraps]
  | succ k ih=>simp [List.replicate_succ,carryLen,next,wraps] at *;exact ih

theorem pulse (mir:Bool) (F:Bits) (T h:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1):
    iterate (step .search (some (BinaryPulse1405.code mir)) F) (C mir T 0 h 0 (cell bs) o) (2*carryLen bs+3)=
      C mir T (exit (wraps bs)) h 0 (cell (next bs)) o:=by
  rcases PulseArithmetic1405.decompose bs with ⟨k,tail,rfl⟩|he
  · have hp:=fit_parts k tail
    rw [hp.1,hp.2.1,hp.2.2]
    exact PulseArithmetic1405.fit mir F T h k tail o (by simp at hT;omega) hh
  · let k:=bs.length
    have hs:bs=List.replicate k true:=he
    have hk:k+1≤T:=hT
    rw [hs]
    have hp:=wrap_parts k
    rw [hp.1,hp.2.1,hp.2.2]
    exact PulseArithmetic1405.wrap mir F T h k o hk hh

theorem pulse_live (mir:Bool) (F:Bits) (T h j:Nat) (bs o:Bits) (hT:bs.length+1≤T) (hh:h≤F.length+1) (hj:j<2*carryLen bs+3):
    (iterate (step .search (some (BinaryPulse1405.code mir)) F) (C mir T 0 h 0 (cell bs) o) j).state<4:=by
  rcases PulseArithmetic1405.decompose bs with ⟨k,tail,rfl⟩|he
  · have hp:=fit_parts k tail
    rw [hp.1] at hj
    exact live mir false F T h k j _ o (PulseArithmetic1405.cell_lt _) (fun a ha=>PulseArithmetic1405.carry_prefix k (false::tail) a ha) (PulseArithmetic1405.marker_next k tail) (by simp at hT;omega) hh hj
  · let k:=bs.length
    have hs:bs=List.replicate k true:=he
    have hk:k+1≤T:=hT
    rw [hs,(wrap_parts k).1] at hj
    rw [hs]
    have hc:∀ a<k,cell (List.replicate k true) (a+1)=2:=by intro a ha;simpa using PulseArithmetic1405.carry_prefix k [] a ha
    exact live mir true F T h k j _ o (PulseArithmetic1405.cell_lt _) hc (PulseArithmetic1405.sentinel_next k) hk hh hj

theorem next_value (bs:Bits):value (next bs)=if wraps bs then 0 else value bs+1:=by
  rcases PulseArithmetic1405.decompose bs with ⟨k,tail,rfl⟩|he
  · have hp:=fit_parts k tail
    rw [hp.2.1,hp.2.2]
    exact PulseArithmetic1405.fit_value k tail
  · let k:=bs.length
    have hs:bs=List.replicate k true:=he
    rw [hs,(wrap_parts k).2.1,(wrap_parts k).2.2]
    exact PulseArithmetic1405.value_all_false k

theorem wraps_exact (bs:Bits):wraps bs=true ↔ value bs+1=2^bs.length:=by
  rcases PulseArithmetic1405.decompose bs with ⟨k,tail,rfl⟩|he
  · rw [(fit_parts k tail).2.2]
    have h:=PulseArithmetic1405.value_bound (List.replicate k false++true::tail)
    rw [PulseArithmetic1405.fit_value] at h
    simp only [List.length_append,List.length_replicate,List.length_cons] at h ⊢
    simp;omega
  · let k:=bs.length
    have hs:bs=List.replicate k true:=he
    rw [hs,(wrap_parts k).2.2,List.length_replicate,PulseArithmetic1405.value_all_true]
    simp

#print axioms pulse
#print axioms pulse_live
#print axioms wraps_exact
end ATG.PaperII.PulseLive1413
