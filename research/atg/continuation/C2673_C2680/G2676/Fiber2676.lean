import Std
namespace ATG.G2676

def compatible (p:Nat→Option Bool) (z:Nat→Bool) : Prop :=
  ∀ i b,p i=some b→z i=b
def base (p:Nat→Option Bool) (k:Nat) : Bool := (p k).getD true
def off (p:Nat→Option Bool) (v k:Nat) : Bool :=
  if k=v then false else base p k

theorem base_compatible (p:Nat→Option Bool) : compatible p (base p) := by
  intro i b h; simp [base,h]

theorem off_compatible (p:Nat→Option Bool) (v:Nat) (hv:p v=none) :
    compatible p (off p v) := by
  intro i b h
  by_cases hi:i=v
  · subst i; rw [hv] at h; contradiction
  · simp [off,hi,base,h]

/-- No possibly complemented coordinate, nor any constant, can represent
an AND of two independently free coordinates on a coordinate cylinder. -/
theorem no_unary_literal (p:Nat→Option Bool) (i j k:Nat)
    (hij:i≠j) (hi:p i=none) (hj:p j=none) (f:Bool→Bool) :
    ¬ (∀ z,compatible p z→(z i && z j)=f (z k)) := by
  intro h
  have hb:=h (base p) (base_compatible p)
  have hval:f (base p k)=true:=by simpa [base,hi,hj] using hb.symm
  by_cases hk:k=i
  · have hneq:k≠j:=by intro he; exact hij (hk.symm.trans he)
    have h' := h (off p j) (off_compatible p j hj)
    have heq:off p j k=base p k:=by simp [off,hneq]
    rw [heq,hval] at h'
    simp [off,hij] at h'
  · have h' := h (off p i) (off_compatible p i hi)
    have heq:off p i k=base p k:=by simp [off,hk]
    rw [heq,hval] at h'
    simp [off] at h'

/-- If every output cross-bit is a literal (or constant), every left
coordinate is fixed OR every right coordinate is fixed. This is a
structural obstruction, not a lower bound on arbitrary Boolean circuits. -/
theorem one_side_fixed (p:Nat→Option Bool) (m:Nat)
    (h : ∀ i<m,∀ j<m,∃ (k:Nat) (f:Bool→Bool),∀ z,compatible p z→(z i && z (m+j))=f (z k)) :
    (∀ i<m,p i≠none) ∨ (∀ j<m,p (m+j)≠none) := by
  by_cases hleft:∀ i<m,p i≠none
  · exact Or.inl hleft
  · right; intro j hj hfree
    have hex:∃ i,i<m ∧ p i=none:=by
      by_cases hn:∃ i,i<m ∧ p i=none
      · exact hn
      · exact False.elim (hleft (fun i hi he=>hn ⟨i,hi,he⟩))
    obtain ⟨i,hi,he⟩:=hex
    obtain ⟨k,f,hf⟩:=h i hi j hj
    exact no_unary_literal p i (m+j) k (by omega) he hfree f hf

#print axioms base_compatible
#print axioms off_compatible
#print axioms no_unary_literal
#print axioms one_side_fixed
end ATG.G2676
