import BinaryPVGrammarIndependence
import GrammarCYKAlgorithm

/-! Genuine formed binary function codes for marker, predecessor of the
word length, and the POW2 target language. No oracle or unbounded power
operation is installed as a symbol. -/
namespace ATG.BinaryPVNamedPower
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVCut
open ATG.BinaryPVGrammarBits ATG.GrammarCYKAlgorithm ATG.PowerGrammarHorizon
open ATG.NonstandardStrings ATG.CanonicalStrings
noncomputable section
set_option maxHeartbeats 1000000

def notCode:Code 1:=.notation (.compose one) (.compose z) (.compose z) (.compose one)
def notT {n:Nat}(t:Term n):Term n:=.app notCode (fun _=>t)
def nzCode:Code 1:=.compose (notT (notT (.var 0)))
def nzT {n:Nat}(t:Term n):Term n:=.app nzCode (fun _=>t)

theorem not_exact (x:Nat):evalCode notCode (fun _=>x)=if x=0 then 1 else 0:=by
  unfold notCode
  rw [evalCode,recValue]
  by_cases h:x=0
  · simp [h,capValue,evalCode,evalTerm,one,succ,z]
  · simp [h,capValue,evalCode,evalTerm,one,succ,z]

theorem nz_exact (x:Nat):evalCode nzCode (fun _=>x)=if x=0 then 0 else 1:=by
  change evalCode notCode (fun _=>evalCode notCode (fun _=>x))=_
  rw [not_exact,not_exact]
  split <;>simp_all

def predSizeCode:Code 1:=
  .notation (.compose z) (.compose (len (.var 1))) (.compose (len (.var 1))) (.compose (len (.var 0)))
def predSizeT {n:Nat}(t:Term n):Term n:=.app predSizeCode (fun _=>t)

theorem predSize_exact (a:Nat):evalCode predSizeCode (fun _=>a)=a.size-1:=by
  unfold predSizeCode
  rw [evalCode,recValue]
  by_cases h:a=0
  · simp [h,capValue,evalCode,evalTerm,len,z,Nat.size_zero]
  · have hlen:a.size=(a/2).size+1:=by
      simpa [msp] using size_half a h
    rw [dif_neg h]
    simp only [ite_self]
    change capValue (a/2).size a.size=a.size-1
    rw [capValue_eq (by omega)]
    omega

def powerCode:Code 1:=
  .notation (.compose z) (.compose (.var 0)) (.compose (notT (.var 1))) (.compose one)
def powerT {n:Nat}(t:Term n):Term n:=.app powerCode (fun _=>t)

theorem power_bound (a:Nat):evalCode powerCode (fun _=>a)≤1:=by
  unfold powerCode
  exact notation_bound (n:=0) (.compose z) (.compose (.var 0)) (.compose (notT (.var 1))) (.compose one) (fun _=>a)

theorem power_zero:evalCode powerCode (fun _=>0)=0:=by
  unfold powerCode
  rw [evalCode,recValue]
  simp [capValue,evalCode,evalTerm,z,one,succ]

theorem power_even (y:Nat)(hy:y≠0):
    evalCode powerCode (fun _=>2*y)=evalCode powerCode (fun _=>y):=by
  unfold powerCode
  change recValue _ _ _ _ (tail (fun _=>2*y)) (2*y)=recValue _ _ _ _ (tail (fun _=>y)) y
  have hx:tail (fun _=>2*y)=(tail (fun _=>y):Args 0):=by funext j;exact Fin.elim0 j
  rw [hx,recValue_even _ _ _ _ _ y hy]
  · rfl
  · exact power_bound y

theorem power_odd (y:Nat):evalCode powerCode (fun _=>2*y+1)=if y=0 then 1 else 0:=by
  unfold powerCode
  change recValue _ _ _ _ (tail (fun _=>2*y+1)) (2*y+1)=_
  rw [recValue_odd]
  · exact not_exact y
  · change evalCode notCode (fun _=>y)≤1
    rw [not_exact]
    split <;>omega

theorem powers_even (y:Nat)(hy:y≠0):(∃ k:Nat,2*y=2^k)↔∃ k:Nat,y=2^k:=by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero=>simp at hk
    | succ k=>exact ⟨k,by rw [pow_succ] at hk;omega⟩
  · rintro ⟨k,hk⟩
    exact ⟨k+1,by rw [pow_succ,hk];omega⟩

theorem powers_odd (y:Nat):(∃ k:Nat,2*y+1=2^k)↔y=0:=by
  constructor
  · rintro ⟨k,hk⟩
    cases k with
    | zero=>simp at hk;omega
    | succ k=>rw [pow_succ] at hk;omega
  · rintro rfl;exact ⟨0,rfl⟩

theorem power_exact (a:Nat):evalCode powerCode (fun _=>a)=1↔∃ k:Nat,a=2^k:=by
  induction a using Nat.binaryRec' with
  | zero=>
    rw [power_zero]
    constructor
    · intro h;omega
    · rintro ⟨k,h⟩;have hp:=Nat.two_pow_pos k;omega
  | bit b y hy ih=>
    cases b with
    | false=>
      have hn:y≠0:=by intro h;have hh:=hy h;contradiction
      rw [Nat.bit_val]
      change evalCode powerCode (fun _=>2*y)=1↔∃ k,2*y=2^k
      rwa [power_even y hn,powers_even y hn]
    | true=>
      rw [Nat.bit_val]
      change evalCode powerCode (fun _=>2*y+1)=1↔∃ k,2*y+1=2^k
      rw [power_odd,powers_odd]
      split <;>simp_all

/-- Marker-only raw string means the natural binary representation is
a power of two. The length minus its marker position is checked by a
second independently formed power predicate. -/
def rawPowerCode:Code 1:=.compose (mul (powerT (.var 0)) (powerT (predSizeT (.var 0))))
def markedCode:Code 1:=nzCode

theorem marked_exact (a:Nat):evalCode markedCode (fun _=>a)=1↔0<a.bits.length:=by
  rw [markedCode,nz_exact,Nat.size_eq_bits_len]
  by_cases h:a=0
  · simp [h]
  · have he:a.bits.length≠0:=by
      intro hh
      have hem:a.bits=[]:=List.length_eq_zero_iff.mp hh
      have hdec:=decode_bits a
      rw [hem] at hdec
      exact h hdec.symm
    rw [if_neg h]
    exact ⟨fun _=>by rw [←Nat.size_eq_bits_len];exact Nat.pos_of_ne_zero he,fun _=>rfl⟩

theorem raw_power_numeric (a:Nat):evalCode rawPowerCode (fun _=>a)=1↔
    (∃ k:Nat,a=2^k)∧(∃ k:Nat,a.size-1=2^k):=by
  change evalCode powerCode (fun _=>a)*evalCode powerCode (fun _=>evalCode predSizeCode (fun _=>a))=1↔_
  rw [predSize_exact,show ∀ x y:Nat,x*y=1↔x=1∧y=1 from fun x y=>by
    constructor
    · intro h
      have hx:1≤x:=by
        by_contra hn
        have he:x=0:=by omega
        simp [he] at h
      have hy:1≤y:=by
        by_contra hn
        have he:y=0:=by omega
        simp [he] at h
      have h1:=Nat.mul_le_mul_left x hy
      have h2:=Nat.mul_le_mul_right y hx
      simp only [Nat.mul_one,Nat.one_mul] at h1 h2
      omega
    · rintro ⟨rfl,rfl⟩;rfl,power_exact,power_exact]

#print axioms not_exact
#print axioms nz_exact
#print axioms predSize_exact
#print axioms power_bound
#print axioms power_zero
#print axioms power_even
#print axioms power_odd
#print axioms powers_even
#print axioms powers_odd
#print axioms power_exact
#print axioms marked_exact
#print axioms raw_power_numeric
end
end ATG.BinaryPVNamedPower
