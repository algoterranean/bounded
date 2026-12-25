import PaperIVVerifierTyped1089
import PaperIVNativeTableauCount1088
import PaperIVCountingEquiv1088
import PaperIVCountingReduction1088
namespace ATG.PaperIVNativeCoordinate1089
open ATG.PaperIVExprProgram1089 ATG.PaperIVNativeCounting1088 ATG.PaperIVNativeTableauCount1088
open ATG.PaperIVCounting1088 ATG.PaperIVCoordinate1087
open ATG.PaperIVBalanced1079 ATG.PaperIVBalanced1080
open ATG.PaperIVVerifier1088 PNP.Complexity

def compiled (V : ClockVerifier) (x : List Bool) : Compiled (width V x) :=
  verifierCompiled V.tm x (width V x) (clockBudget V x)

def nativeSource (V : ClockVerifier) (x : List Bool) : List Bool :=
  let C := compiled V x
  circuitSourceBits C.G (outputWire C.out)

def nativeQuery (V : ClockVerifier) (x : List Bool) : List Bool :=
  let C := compiled V x
  circuitQueryBits C.G (outputWire C.out)

theorem native_compiled_count (V : ClockVerifier) (x : List Bool) :
    nativeCount V x=Nat.card (AcceptingInputs (compiled V x).G (outputWire (compiled V x).out)) := by
  rw [count_acceptedBits]
  apply Nat.card_congr
  exact Equiv.subtypeEquivRight (fun w =>
    (clockAccept_iff V x (List.ofFn w)).trans
      (verifier_compiled_exact V.tm x (clockBudget V x) w).symm)

theorem native_query_count (V : ClockVerifier) (x : List Bool) (d : Nat) (hd : 2≤d) :
    acceptedCount d (nativeQuery V x)=nativeCount V x := by
  rw [nativeQuery,circuitQueryBits_count _ _ d hd,←native_compiled_count]

theorem native_source_count (V : ClockVerifier) (x : List Bool) :
    sourceCount (nativeSource V x)=nativeCount V x := by
  have h := native_query_count V x 2 (by decide)
  change acceptedCount 2 (reduction (nativeSource V x))=nativeCount V x at h
  rwa [reduction_count_all _ 2 (by decide)] at h

theorem native_query_mod (V : ClockVerifier) (x : List Bool) (p d : Nat) (hd : 2≤d) :
    modAccept p d (nativeQuery V x)=true ↔ nativeCount V x%p≠0 := by
  simp [modAccept,native_query_count V x d hd]

def gateBound (V : ClockVerifier) (L : Nat) :=
  let D := PNP.Complexity.Polynomial.eval V.width L
  let T := PNP.Complexity.Polynomial.eval V.clock (2*L+2+D)
  let F := V.states+6+10*(2*L+2+D+T+1)
  8*F+T*(4*F*(12+40*V.states))

theorem compiled_bound (V : ClockVerifier) (x : List Bool) :
    (compiled V x).gates≤gateBound V x.length :=
  verifier_compiled_size V.tm x (width V x) (clockBudget V x)

theorem query_size_bound (V : ClockVerifier) (x : List Bool) :
    (nativeQuery V x).length≤
      8*(9*(width V x+gateBound V x.length)+3)^2+
      16*(9*(width V x+gateBound V x.length)+3)+6 := by
  rw [nativeQuery,circuitQueryBits_length]
  have hg := compiled_bound V x
  have hp := Nat.pow_le_pow_left
    (show 9*(width V x+(compiled V x).gates)+3≤9*(width V x+gateBound V x.length)+3 by omega) 2
  omega

theorem native_serialized_count_reduction (V : ClockVerifier) (d : Nat) (hd : 2≤d) :
    ∃ R : List Bool → List Bool, (∀ x, acceptedCount d (R x)=nativeCount V x) ∧
      ∀ x, (R x).length≤8*(9*(width V x+gateBound V x.length)+3)^2+
      16*(9*(width V x+gateBound V x.length)+3)+6 :=
  ⟨nativeQuery V,fun x => native_query_count V x d hd,query_size_bound V⟩

theorem gateBound_poly (V : ClockVerifier) : PNP.Complexity.Polynomial.PolyDom (gateBound V) := by
  let P := PNP.Complexity.Polynomial
  let D := PNP.Complexity.Polynomial.eval V.width
  let T := fun L : Nat => PNP.Complexity.Polynomial.eval V.clock (2*L+2+D L)
  have hD : PNP.Complexity.Polynomial.PolyDom D := PNP.Complexity.Polynomial.polyDom_eval V.width
  have hT : PNP.Complexity.Polynomial.PolyDom T := by
    refine ⟨PNP.Complexity.Polynomial.compose V.clock
      (PNP.Complexity.Polynomial.add [2,2] V.width),?_⟩
    intro L
    rw [PNP.Complexity.Polynomial.eval_compose,PNP.Complexity.Polynomial.eval_add]
    change PNP.Complexity.Polynomial.eval V.clock (2*L+2+D L) ≤
      PNP.Complexity.Polynomial.eval V.clock (2+L*(2+L*0)+D L)
    apply PNP.Complexity.Polynomial.eval_mono
    omega
  have hL := PNP.Complexity.Polynomial.polyDom_id
  let F := fun L : Nat => V.states+6+10*(2*L+2+D L+T L+1)
  have hF : PNP.Complexity.Polynomial.PolyDom F := by
    exact PNP.Complexity.Polynomial.polyDom_add (PNP.Complexity.Polynomial.polyDom_const _)
      (PNP.Complexity.Polynomial.polyDom_mul (PNP.Complexity.Polynomial.polyDom_const _)
       (PNP.Complexity.Polynomial.polyDom_add
        (PNP.Complexity.Polynomial.polyDom_add
         (PNP.Complexity.Polynomial.polyDom_add
          (PNP.Complexity.Polynomial.polyDom_add
           (PNP.Complexity.Polynomial.polyDom_mul (PNP.Complexity.Polynomial.polyDom_const _) hL)
           (PNP.Complexity.Polynomial.polyDom_const _)) hD) hT)
        (PNP.Complexity.Polynomial.polyDom_const _)))
  exact PNP.Complexity.Polynomial.polyDom_add
    (PNP.Complexity.Polynomial.polyDom_mul (PNP.Complexity.Polynomial.polyDom_const _) hF)
    (PNP.Complexity.Polynomial.polyDom_mul hT
      (PNP.Complexity.Polynomial.polyDom_mul
        (PNP.Complexity.Polynomial.polyDom_mul (PNP.Complexity.Polynomial.polyDom_const _) hF)
        (PNP.Complexity.Polynomial.polyDom_const _)))

theorem native_query_size_polynomial (V : ClockVerifier) :
    ∃ p : PNP.Complexity.Polynomial, ∀ x,
      (nativeQuery V x).length≤PNP.Complexity.Polynomial.eval p x.length := by
  let U := fun L : Nat => 9*(PNP.Complexity.Polynomial.eval V.width L+gateBound V L)+3
  have hu : PNP.Complexity.Polynomial.PolyDom U :=
    PNP.Complexity.Polynomial.polyDom_add
      (PNP.Complexity.Polynomial.polyDom_mul
        (PNP.Complexity.Polynomial.polyDom_const 9)
        (PNP.Complexity.Polynomial.polyDom_add
          (PNP.Complexity.Polynomial.polyDom_eval V.width) (gateBound_poly V)))
      (PNP.Complexity.Polynomial.polyDom_const 3)
  have h : PNP.Complexity.Polynomial.PolyDom (fun L => 8*(U L*U L)+16*U L+6) :=
    PNP.Complexity.Polynomial.polyDom_add
      (PNP.Complexity.Polynomial.polyDom_add
        (PNP.Complexity.Polynomial.polyDom_mul
          (PNP.Complexity.Polynomial.polyDom_const 8)
          (PNP.Complexity.Polynomial.polyDom_mul hu hu))
        (PNP.Complexity.Polynomial.polyDom_mul
          (PNP.Complexity.Polynomial.polyDom_const 16) hu))
      (PNP.Complexity.Polynomial.polyDom_const 6)
  obtain ⟨p,hp⟩ := h
  refine ⟨p,fun x => (query_size_bound V x).trans ?_⟩
  simpa [U,width,pow_two] using hp x.length

#print axioms gateBound_poly
#print axioms native_query_size_polynomial
#print axioms native_compiled_count
#print axioms native_query_count
#print axioms native_source_count
#print axioms native_query_mod
#print axioms compiled_bound
#print axioms query_size_bound
#print axioms native_serialized_count_reduction
end ATG.PaperIVNativeCoordinate1089
