import GuardedOrbitCover
import Mathlib.Algebra.BigOperators.Fin

/-! Paper III Rev941 verified partial-success amplification, finite
output correction and actual unary-symbol bit encoding. The success of
a supplied evaluator remains a hypothesis, not invented from a count. -/
namespace ATG.GuardedOrbitCover
open Finset BigOperators
noncomputable section

def symbolBits (q : Nat) (v : ZMod q) : List Bool :=
  List.replicate v.val true ++ List.replicate (q-1-v.val) false

theorem symbolBits_length (q : Nat) [NeZero q] (v : ZMod q) :
    (symbolBits q v).length=q-1 := by
  simp [symbolBits]
  have hv := ZMod.val_lt v
  omega

theorem symbolBits_count (q : Nat) (v : ZMod q) :
    (symbolBits q v).count true=v.val := by
  simp [symbolBits,List.count_replicate]

def groupBits {q N : Nat} (x : Fin N→ZMod q) : List Bool :=
  (List.ofFn (fun i=>symbolBits q (x i))).flatten

theorem groupBits_length (q N : Nat) [NeZero q] (x : Fin N→ZMod q) :
    (groupBits x).length=N*(q-1) := by
  rw [groupBits,List.length_flatten,List.map_ofFn]
  simp [symbolBits_length,List.sum_ofFn]

theorem groupBits_count (q N : Nat) (x : Fin N→ZMod q) :
    (groupBits x).count true=∑ i : Fin N,(x i).val := by
  rw [groupBits,List.count_flatten,List.map_ofFn,List.sum_ofFn]
  simp [symbolBits_count]

theorem groupBits_residue (q N : Nat) [NeZero q] (x : Fin N→ZMod q) :
    ((groupBits x).count true : ZMod q)=∑ i,x i := by
  rw [groupBits_count,Nat.cast_sum]
  simp [ZMod.natCast_val]

/-- All accepted outputs of the evaluator are correct. A failed output is
none, rather than an untrusted residue. Menu evaluation returns the first
successful corrected result, never the value of an unsuccessful query. -/
def correctedFirst {q N : Nat} (eval : (Fin N→ZMod q)→Option (ZMod q))
    (x : Fin N→ZMod q) : List (Fin N→ZMod q)→Option (ZMod q)
  | [] => none
  | z::zs =>
    match eval (x+z) with
    | none => correctedFirst eval x zs
    | some v => some (v-∑ i,z i)

theorem correctedFirst_sound {q N : Nat}
    (eval : (Fin N→ZMod q)→Option (ZMod q))
    (heval : ∀ x v, eval x=some v → v=(∑ i,x i))
    (x : Fin N→ZMod q) (z : List (Fin N→ZMod q)) (v : ZMod q)
    (hv : correctedFirst eval x z=some v) : v=∑ i,x i := by
  induction z with
  | nil => simp [correctedFirst] at hv
  | cons a z ih =>
    cases ha : eval (x+a) with
    | none =>
      apply ih
      simpa [correctedFirst,ha] using hv
    | some w =>
      have h := heval _ _ ha
      simp [correctedFirst,ha] at hv
      subst v
      rw [h]
      exact qary_sum_correction q N x a

theorem correctedFirst_exists {q N : Nat}
    (eval : (Fin N→ZMod q)→Option (ZMod q))
    (x : Fin N→ZMod q) (z : List (Fin N→ZMod q))
    (hgood : ∃ g∈z,∃ v,eval (x+g)=some v) :
    ∃ v,correctedFirst eval x z=some v := by
  induction z with
  | nil => simp at hgood
  | cons a z ih =>
    cases ha : eval (x+a) with
    | some v =>
      exact ⟨v-∑ i,a i,by simp [correctedFirst,ha]⟩
    | none =>
      obtain ⟨g,hg,v,hv⟩ := hgood
      rcases List.mem_cons.mp hg with rfl|hg
      · rw [ha] at hv
        contradiction
      · obtain ⟨v',hv'⟩ := ih ⟨g,hg,v,hv⟩
        exact ⟨v',by simpa [correctedFirst,ha] using hv'⟩

def acceptedInputs {q N : Nat} [NeZero q]
    (eval : (Fin N→ZMod q)→Option (ZMod q)) : Finset (Fin N→ZMod q) :=
  Finset.univ.filter (fun x=>(eval x).isSome)

/-- Exact erasure-amplified full-domain group-sum function using the
same polynomial-size fixed menu for every x. No assumption of the
candidate's success at a particular chosen input. -/
theorem checked_group_amplification (q N B : Nat) [NeZero q] (hB : 0<B)
    (eval : (Fin N→ZMod q)→Option (ZMod q))
    (heval : ∀ x v,eval x=some v → v=∑ i,x i)
    (hdensity : Fintype.card (Fin N→ZMod q)≤B*(acceptedInputs eval).card) :
    ∃ z : List (Fin N→ZMod q),z.length=B*(N*q+1) ∧
      ∀ x,correctedFirst eval x z=some (∑ i,x i) := by
  obtain ⟨z,hz,hcover⟩ := qary_shift_cover q N B (acceptedInputs eval) hB hdensity
  refine ⟨z,hz,?_⟩
  intro x
  obtain ⟨g,hg,hm⟩ := hcover x
  have hgood : (eval (x+g)).isSome := (Finset.mem_filter.mp hm).2
  obtain ⟨v,hv⟩ : ∃ v,eval (x+g)=some v := by
    cases h : eval (x+g) with
    | none => simp [h] at hgood
    | some v => exact ⟨v,rfl⟩
  obtain ⟨w,hw⟩ := correctedFirst_exists eval x z ⟨g,hg,v,hv⟩
  have he := correctedFirst_sound eval heval x z w hw
  rwa [←he]

#print axioms symbolBits_length
#print axioms symbolBits_count
#print axioms groupBits_length
#print axioms groupBits_count
#print axioms groupBits_residue
#print axioms correctedFirst_sound
#print axioms correctedFirst_exists
#print axioms checked_group_amplification
end
end ATG.GuardedOrbitCover
