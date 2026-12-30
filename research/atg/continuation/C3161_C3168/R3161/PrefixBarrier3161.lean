import Std
namespace PrefixBarrier3161

/-- A literal universal-open no-passage certificate for a suffix stays
    valid after any prefix of genuine candidate records; the old source
    ignores those extra records. Not a new KPT witnessing theorem. -/
theorem append_prefix_barrier (r p:Nat) (Q:Nat→Prop)
    (h:∃ i<r,¬Q (p+i)) : ∃j<p+r,¬Q j := by
  obtain ⟨i,hi,hbad⟩:=h
  exact ⟨p+i,by omega,hbad⟩

theorem extend_teacher (r p:Nat)(Q:Nat→Prop)
    (suffix_cert:(∀i<r,Q (p+i))→False) :
    (∀j<p+r,Q j)→False := by
  intro h
  apply suffix_cert
  intro i hi
  exact h (p+i) (by omega)

/-- Literal NO semantics: a valid physical NO receipt passes against
    invalid challenge, then fails on the exact same raw with valid challenge.
    Actual checker additionally requires actual history and clock, supplied
    unchanged here. -/
def passNO (hist clock valid:Bool) : Bool := hist && clock && !valid

theorem same_NO_repeat (hist clock v0 v1:Bool)
    (hh:hist=true)(hc:clock=true)(h0:v0=false)(h1:v1=true) :
    passNO hist clock v0=true ∧ passNO hist clock v1=false := by
  simp [passNO,hh,hc,h0,h1]

def padDegree (m b:Nat) := m * 2^b

theorem padDegree_large (m b:Nat) : m≤padDegree m b := by
  have h:1≤2^b := Nat.one_le_pow _ _ (by decide)
  unfold padDegree
  simpa using Nat.mul_le_mul_left m h

theorem padDegree_lt {m n b c:Nat}(hm:m<n)(hb:b≤c) :
    padDegree m b<padDegree n c := by
  have hp:0<2^b := Nat.pow_pos (by decide)
  have hbc:2^b≤2^c := Nat.pow_le_pow_right (by decide) hb
  unfold padDegree
  exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hm hp)
    (Nat.mul_le_mul_left _ hbc)

theorem transfer_infinite (f g:Nat→Prop)
    (D:Nat→Nat)
    (bridge:∀ n,f (D n)→g n)
    (inf:∀N,∃n≥N,f (D n)) : ∀N,∃n≥N,g n := by
  intro N
  obtain ⟨n,hn,hf⟩:=inf N
  exact ⟨n,hn,bridge n hf⟩

#print axioms append_prefix_barrier
#print axioms extend_teacher
#print axioms same_NO_repeat
#print axioms padDegree_large
#print axioms padDegree_lt
#print axioms transfer_infinite
end PrefixBarrier3161
