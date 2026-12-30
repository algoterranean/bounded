import Std
namespace ROOT2263
theorem valid_pair_selection {I W : Type} (Good : I → W → Prop)
    (xs : List (I × W)) (p : I × W) (h : p ∈ xs ∧ Good p.1 p.2) :
    ∃ i w, (i,w) ∈ xs ∧ Good i w := ⟨p.1,p.2,h.1,h.2⟩
theorem omitted_all_indices {I W : Type}
    (TermI : I → Prop) (TermW : W → Prop) (Good : I × W → Prop)
    (PairTerm : I × W → Prop)
    (closed : ∀ i w,TermI i → TermW w → PairTerm (i,w))
    (avoid : ∀ p,PairTerm p → ¬Good p) :
    ∀ i w,TermI i → TermW w → ¬Good (i,w) :=
  fun i w hi hw => avoid (i,w) (closed i w hi hw)
theorem transport_omission {S I W : Type} (Synt : S → Prop)
    (Good : I × W → Prop) (Represented : I × W → Prop)
    (transport : S → I × W)
    (sound : ∀ s,Synt s → Good (transport s))
    (represented : ∀ s, Synt s → Represented (transport s))
    (avoid : ∀ p,Represented p → ¬Good p) :
    ∀ s, ¬Synt s := by
  intro s hs;exact avoid (transport s) (represented s hs) (sound s hs)
theorem actual_solution_from_seed {S I Z R P : Type} (g : S → I × Z × R × P)
    (validSeed : S → Prop) (accept : Z → R → P → Prop)
    (h : ∀ s,validSeed s → accept (g s).2.1 (g s).2.2.1 (g s).2.2.2)
    (s : S) (hs : validSeed s) (z : Z) (r : R)
    (hz : (g s).2.1=z) (hr : (g s).2.2.1=r) : ∃ p,accept z r p :=
  ⟨(g s).2.2.2, by rw [←hz,←hr];exact h s hs⟩
theorem selected_mass (T A Fail Bad q : Nat) (hq : 0<q)
    (hA : T ≤ q*A) (hf : 20*q*Fail≤T) (hb : Bad≤Fail) : 20*Bad≤A := by
  have h1 : q*(20*Bad) ≤ q*A := by
    calc
      q*(20*Bad)=20*q*Bad := by rw [Nat.mul_left_comm,Nat.mul_assoc]
      _ ≤ 20*q*Fail := Nat.mul_le_mul_left _ hb
      _ ≤ T := hf
      _ ≤ q*A := hA
  exact Nat.le_of_mul_le_mul_left h1 hq
theorem conditional_nonproof {P : Prop} (Find : Prop)
    (implies : P → Find) (noFind : ¬Find) : ¬P := fun hp=>noFind (implies hp)
theorem no_certificate_for_both {P Q : Prop} (std : Q) (sound : P → ¬Q) : ¬P :=
  fun p=>sound p std
#print axioms valid_pair_selection
#print axioms omitted_all_indices
#print axioms transport_omission
#print axioms actual_solution_from_seed
#print axioms selected_mass
#print axioms conditional_nonproof
#print axioms no_certificate_for_both
end ROOT2263
