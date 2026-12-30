import BinaryPVProof
namespace DisjunctiveObject2723
open ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof
open ATG.BinaryPVBaseAxioms

def smallBody {n : Nat} (checker : Code 2) (φ cap : Term n) : Form (n+1) :=
  .and (.le (len (.var 0)) (weaken cap))
    (.eq (.app checker ![weaken φ,.var 0]) one)

def short {n : Nat} (checker : Code 2) (φ cap : Term n) : Form n :=
  .some (smallBody checker φ cap)

theorem appendHyp {n : Nat} {Γ : List (Form n)} {p q : Form n}
    (d : Derives Γ p) : Derives (q::Γ) p :=
  Derives.weak (fun _ hr=>List.mem_cons_of_mem _ hr) d

theorem both_from_not_or {n : Nat} (Γ : List (Form n)) (A B : Form n)
    (h : Derives Γ (.not (.or (.not A) (.not B)))) :
    Derives Γ (.and A B) := by
  apply Derives.andI
  · apply Derives.dne
    apply Derives.notI
    exact Derives.notE (appendHyp h) (Derives.orL (Derives.hyp (by simp)))
  · apply Derives.dne
    apply Derives.notI
    exact Derives.notE (appendHyp h) (Derives.orR (Derives.hyp (by simp)))

/-- Actual object-PV disjunctive certificate, no semantic SAT decision. -/
theorem not_both_disjunctive {n : Nat} (Γ : List (Form n)) (A B : Form n)
    (h : Derives Γ (.not (.and A B))) :
    Derives Γ (.or (.not A) (.not B)) := by
  apply Derives.dne
  apply Derives.notI
  have hd : Derives (.not (.or (.not A) (.not B))::Γ)
      (.not (.or (.not A) (.not B))) := Derives.hyp (by simp)
  exact Derives.notE (appendHyp h) (both_from_not_or _ _ _ hd)

/-- The actual object calculus moves a two-free-witness contradiction
to existence-level disjointness. The input derivation is the real
open append-plus-soundness proof obligation, not an assumed truth. -/
theorem two_witness_exclusion {n : Nat} (Γ : List (Form n)) (P Q : Form (n+1))
    (d : Derives (subst (liftSub (shiftSub n)) Q :: up P ::
      (Γ.map up).map up) .falsum) :
    Derives Γ (.not (.and (.some P) (.some Q))) := by
  apply Derives.notI
  let H : Form n := .and (.some P) (.some Q)
  let C : List (Form n) := H::Γ
  have hh : Derives C H := Derives.hyp (by simp [C])
  apply Derives.exE (q:=.falsum) (Derives.andL hh)
  let C1 : List (Form (n+1)) := P::C.map up
  have hH : Derives C1 (up H) := Derives.hyp (by simp [C1,C])
  have hQ : Derives C1 (.some (subst (liftSub (shiftSub n)) Q)) :=
    Derives.andR hH
  exact Derives.exE (q:=.falsum) hQ (by
    change Derives (subst (liftSub (shiftSub n)) Q :: C1.map up) .falsum
    apply Derives.weak _ d
    intro r hr
    simp only [List.mem_cons] at hr
    rcases hr with he|he|he
    · simp [he]
    · simp [C1,he]
    · simp only [C1,C,List.map_cons,List.mem_cons]
      exact Or.inr (Or.inr (Or.inr he)))

/-- Literal proof-checker formula and caps, retaining actual argument
orientation and de Bruijn witness variables. -/
theorem certified_pair {n : Nat} (Γ : List (Form n)) (checker : Code 2)
    (φ ψ cφ cψ : Term n)
    (d : Derives (subst (liftSub (shiftSub n)) (smallBody checker ψ cψ) ::
      up (smallBody checker φ cφ) :: (Γ.map up).map up) .falsum) :
    Derives Γ (.or (.not (short checker φ cφ)) (.not (short checker ψ cψ))) :=
  not_both_disjunctive Γ _ _
    (two_witness_exclusion Γ _ _ d)

#print axioms both_from_not_or
#print axioms not_both_disjunctive
#print axioms two_witness_exclusion
#print axioms certified_pair
end DisjunctiveObject2723
