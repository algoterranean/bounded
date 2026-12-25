import PaperIVCoordinateBitSteps1088
namespace ATG.PaperIVSmallRemainder1088
open ATG.BinaryPVCut

/-- Consume one unary modulus cell and one unary register cell at a
time. If modulus ends first, return the remaining register.
Otherwise signal that the register was already below the modulus. -/
def cancel : List Unit → List Unit → Option (List Unit)
  | [],r => some r
  | _::_,[] => none
  | _::p,_::r => cancel p r

theorem cancel_none (p r : List Unit) :
    cancel p r=none ↔ r.length<p.length := by
  induction p generalizing r with
  | nil => simp [cancel]
  | cons a p ih =>
    cases r with
    | nil => simp [cancel]
    | cons b r => simpa [cancel] using ih r

theorem cancel_some (p r s : List Unit)
    (h : cancel p r=some s) :
    p.length≤r.length ∧ s.length=r.length-p.length := by
  induction p generalizing r s with
  | nil => simp [cancel] at h; simp [← h]
  | cons a p ih =>
    cases r with
    | nil => simp [cancel] at h
    | cons b r =>
      obtain ⟨hp,hs⟩ := ih r s (by simpa [cancel] using h)
      simp only [List.length_cons]
      omega

structure ResidueRun where
  value : List Unit
  ticks : Nat

/-- One arithmetic step on explicit unary residues. Operation is
doubling the current residue, adjoining a bit, then canceling a
single copy of p. The cost includes copying, cancellation and rewind
even on the unsuccessful branch. Length operations are instrumentation
only; output uses actual list operations and a constant control bit. -/
def residueStep (p r : List Unit) (b : Bool) : ResidueRun :=
  let t := r++r++ (if b then [()] else [])
  let o := match cancel p t with | none => t | some s => s
  ⟨o, 4*(t.length+p.length+1)⟩

theorem residueStep_exact (p r : List Unit) (b : Bool)
    (hp : 0<p.length) (hr : r.length<p.length) :
    (residueStep p r b).value.length=(2*r.length+b.toNat)%p.length ∧
    (residueStep p r b).ticks≤12*p.length+4 := by
  let t := r++r++ (if b then [()] else [])
  have ht : t.length=2*r.length+b.toNat := by cases b <;> simp [t] <;> omega
  have hb : t.length<2*p.length := by rw [ht]; cases b <;> simp <;> omega
  change (match cancel p t with | none => t | some s => s).length=(2*r.length+b.toNat)%p.length ∧
    4*(t.length+p.length+1)≤12*p.length+4
  refine ⟨?_,by omega⟩
  rw [←ht]
  cases h : cancel p t with
  | none =>
    have hh := (cancel_none p t).1 h
    exact (Nat.mod_eq_of_lt hh).symm
  | some s =>
    obtain ⟨hle,hs⟩ := cancel_some p t s h
    rw [hs,Nat.mod_eq_sub_mod hle,Nat.mod_eq_of_lt (show t.length-p.length<p.length by omega)]

/-- Little-endian bit stream is consumed from the high end by returning
through its tail recursion. The modulus and every residue are unary
but p is an explicitly polynomial numeric cutoff in the oracle protocol. -/
def residueScan (p : List Unit) : List Bool → ResidueRun
  | [] => ⟨[],1⟩
  | b::bs =>
    let r := residueScan p bs
    let z := residueStep p r.value b
    ⟨z.value,r.ticks+z.ticks+1⟩

theorem residueScan_exact (p : List Unit) (bs : List Bool) (hp : 0<p.length) :
    (residueScan p bs).value.length=decodeBits bs%p.length ∧
    (residueScan p bs).ticks≤(12*p.length+5)*bs.length+1 := by
  induction bs with
  | nil => simp [residueScan,decodeBits]
  | cons b bs ih =>
    obtain ⟨hv,ht⟩ := ih
    have hr : (residueScan p bs).value.length<p.length := by rw [hv]; exact Nat.mod_lt _ hp
    obtain ⟨hv',ht'⟩ := residueStep_exact p (residueScan p bs).value b hp hr
    refine ⟨?_,?_⟩
    · change (residueStep p (residueScan p bs).value b).value.length=_
      rw [hv',hv,decodeBits]
      rw [←Nat.mod_add_mod, Nat.mul_mod_mod]
      simp [Nat.add_comm]
    · change (residueScan p bs).ticks+(residueStep p (residueScan p bs).value b).ticks+1 ≤
        (12*p.length+5)*(bs.length+1)+1
      rw [Nat.mul_succ]
      omega

#print axioms cancel_none
#print axioms cancel_some
#print axioms residueStep_exact
#print axioms residueScan_exact
end ATG.PaperIVSmallRemainder1088
