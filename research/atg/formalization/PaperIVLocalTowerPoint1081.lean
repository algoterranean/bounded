import PaperIVLocalTower1081
import PaperIVLocalDescriptor1081

/-! Actual semantic realization of the compact named-generator descriptor:
each stage embeds in the final genuine field and the represented labels
denote a genuine point of the original local system. -/
namespace ATG.PaperIVLocal1081
open ATG.BilinearPath (Line)
open ATG.PaperIVLocal1078 ATG.FivePowerQuotient Polynomial
open ATG.NonstandardStrings
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

def gen (N j : Nat) : StageField N := (stageRoot N)^(2^(N-j))

theorem gen_base (N : Nat) : gen N 0=2 := by simpa [gen] using stage_root N

theorem gen_top (N : Nat) : gen N N=stageRoot N := by simp [gen]

theorem gen_square (N j : Nat) (hj : j<N) : (gen N (j+1))^2=gen N j := by
  unfold gen
  rw [←pow_mul,←pow_succ]
  congr 2
  omega

theorem gen_root_power (N j : Nat) (hj : j≤N) : (gen N j)^(2^j)=2 := by
  unfold gen
  rw [←pow_mul,←pow_add,show N-j+j=N by omega]
  exact stage_root N

/-- Each named generator refers to an actual embedding of its own
irreducible quotient field into the final genuine field. -/
def stageInto (N j : Nat) (hj : j≤N) : StageField j →ₐ[F5] StageField N :=
  AdjoinRoot.liftAlgHom (stagePolynomial j) (Algebra.ofId F5 (StageField N))
    (gen N j) (by simp [stagePolynomial,gen_root_power N j hj]; rw [map_ofNat,sub_self])

theorem stageInto_root (N j : Nat) (hj : j≤N) :
    stageInto N j hj (stageRoot j)=gen N j := by
  unfold stageInto stageRoot
  rw [AdjoinRoot.liftAlgHom_root]

theorem stageInto_injective (N j : Nat) (hj : j≤N) : Function.Injective (stageInto N j hj) :=
  (stageInto N j hj).injective

/-- The embeddings into the final field respect the actual consecutive
stage embeddings, not just individual independent field models. -/
theorem stageInto_compatible (N j : Nat) (hj : j<N) :
    (stageInto N (j+1) (by omega)).comp (stageEmbed j) = stageInto N j (by omega) := by
  apply AdjoinRoot.algHom_ext
  change stageInto N (j+1) (by omega) (stageEmbed j (stageRoot j)) = stageInto N j (by omega) (stageRoot j)
  rw [stage_embed_root,map_pow,stageInto_root,stageInto_root,gen_square N j hj]

/-- Literal coordinate label of each factor refers to a named generator,
not a flattened power word. -/
def namedLine (n i : Nat) : Line (StageField (n+1)) :=
  ⟨gen (n+1) (n+1-i),1,Or.inr one_ne_zero⟩

theorem named_line_copy (n i : Nat) : copyRow (namedLine n i) (namedLine n i) := by
  unfold copyRow
  exact mul_comm _ _

theorem named_line_step (n i : Nat) (hi : i<n) :
    threeRow (namedLine n i) (namedLine n i) (namedLine n (i+1)) := by
  unfold threeRow namedLine
  simp only [mul_one,one_mul]
  rw [←pow_two]
  have hh := gen_square (n+1) (n+1-(i+1)) (by omega)
  rw [show n+1-(i+1)+1=n+1-i by omega] at hh
  exact hh.symm

theorem named_line_last (n : Nat) : lastRow (namedLine n n) (namedLine n n) 2 := by
  unfold lastRow namedLine
  simp only [mul_one]
  rw [←pow_two,show n+1-n=1 by omega]
  exact (gen_square (n+1) 0 (by omega)).trans (gen_base _)

theorem named_stage_point (n : Nat) : ThreePoint (StageField (n+1)) n 2 :=
  ⟨namedLine n,namedLine n,fun i _=>named_line_copy n i,named_line_step n,named_line_last n⟩

/-- Every represented descriptor of the explicit family identifies exactly
these genuine named values; no hidden alternative coordinate is introduced.
The descriptor's local labels are complete, and each binary square row
denotes the required actual equation in the common field. -/
theorem descriptor_geometry {n : Nat} {W : List Bool} (h : SymbolicRecord n W) :
    (∀ t i j, rawBit (address t i j) W ↔ Slot n t i j) ∧
    gen (n+1) 0=2 ∧
    (∀ i j,rawBit (address 1 i j) W → (gen (n+1) i)^2=gen (n+1) j) ∧
    (∀ i≤n, ∀ j, rawBit (address 2 i j) W → (namedLine n i).u=gen (n+1) j) ∧
    (∀ i≤n, ∀ j, rawBit (address 3 i j) W → (namedLine n i).u=gen (n+1) j) ∧
    (∀ i j,rawBit (address 4 i j) W → (namedLine n i).v=1) ∧
    (∀ i j,rawBit (address 5 i j) W → (namedLine n i).v=1) ∧
    ThreePoint (StageField (n+1)) n 2 := by
  refine ⟨symbolic_record_bit h,gen_base _,?_ ,?_ ,?_ ,?_ ,?_ ,named_stage_point n⟩
  · intro i j hj
    have hs := (symbolic_record_bit h 1 i j).mp hj
    have hh : i=j+1 ∧ i≤n+1 := by simpa [Slot] using hs
    rw [hh.1]
    exact gen_square _ _ (by omega)
  · intro i hi j hj
    have hs := (symbolic_record_bit h 2 i j).mp hj
    have hh : i≤n ∧ i+j=n+1 := by simpa [Slot] using hs
    change gen (n+1) (n+1-i)=gen (n+1) j
    rw [show n+1-i=j by omega]
  · intro i hi j hj
    have hs := (symbolic_record_bit h 3 i j).mp hj
    have hh : i≤n ∧ i+j=n+1 := by simpa [Slot] using hs
    change gen (n+1) (n+1-i)=gen (n+1) j
    rw [show n+1-i=j by omega]
  · intro i j _
    rfl
  · intro i j _
    rfl

#print axioms gen_base
#print axioms gen_top
#print axioms gen_square
#print axioms gen_root_power
#print axioms stageInto_root
#print axioms stageInto_injective
#print axioms stageInto_compatible
#print axioms named_line_copy
#print axioms named_line_step
#print axioms named_line_last
#print axioms named_stage_point
#print axioms descriptor_geometry
end
end ATG.PaperIVLocal1081
