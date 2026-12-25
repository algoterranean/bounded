import PaperIVLocalBinary1080
import GuardedClosedSentence
import ChoiceHull

/-! Binary syntax/physical-code crosswalk for the compiled geometric family.
The four actual quantified variables are W, P, d-word, n-word in de
Bruijn order, not an opaque root or semantic value. -/
namespace ATG.PaperIVLocal1080
open ATG.PaperIVLocal1079
open ATG.BinaryPVFOL ATG.BinaryPVLiteralGrammar ATG.BinaryPVConcreteBridge
open ATG.BinaryPVCompositional ATG.BinaryPVInheritedInduction
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings
open ATG.NonstandardStrings
open ATG.BinaryPVCut ATG.GuardedResourcePrograms
open ATG.FiveBoundedRecord (env)
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def nMap : Map 4 := liftMap (liftMap (bindMap (bindMap (fun _ : Nat=>z))))
def sMap : Map 4 := bindMap (bindMap (liftMap (liftMap (fun _ : Nat=>z))))

def GeoBody : Form 4 := compileBound nMap sMap Syn.check
def FactorBody : Form 5 := compileBound (liftMap nMap) (bindMap sMap) FactorSyn.check
def FieldBody : Form 4 := .and GeoBody (.all (.not FactorBody))

theorem geo_binary_shape :
    GeoBinary = .all (.some (.some (.some GeoBody))) := rfl

theorem field_binary_shape :
    FieldBinary = .all (.some (.some (.some FieldBody))) := rfl

theorem source_geo_closed : fullScoped 0 0 GeoSentence := geo_check_scope

theorem source_field_closed : fullScoped 0 0 FieldSentence :=
  ⟨geo_check_scope,ATG.TwoSorted.ChoiceHull.formula_scope_mono _ (by decide : 2≤2) (by decide : 2≤3) factor_scope⟩

theorem geo_body_standard (N D W P : Nat) :
    BinaryPVFOL.Holds standardStructure ![W,P,D,N] GeoBody ↔
      GeoCheck N.size D.size W.bits P.bits := by
  unfold GeoBody
  rw [bound_exact standardBridge, std_absoluteness]
  apply (formula_local Syn.check geo_check_scope
    (n':=env N.size D.size) (s':=geoSEnv W.bits P.bits) ?_ ?_).trans
    (geo_formula_standard N.size D.size W.bits P.bits)
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with | zero=>rfl | succ i=>omega
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with | zero=>rfl | succ i=>omega

theorem factor_body_standard (N D W P Z : Nat) :
    BinaryPVFOL.Holds standardStructure ![Z,W,P,D,N] FactorBody ↔
      FactorCheck N.size D.size W.bits Z.bits := by
  unfold FactorBody
  rw [bound_exact standardBridge,std_absoluteness]
  apply (formula_local FactorSyn.check factor_scope
    (n':=env N.size D.size) (s':=geoSEnv Z.bits W.bits) ?_ ?_).trans
    (factor_formula_standard N.size D.size W.bits Z.bits)
  · intro i hi
    cases i with
    | zero=>rfl
    | succ i=>cases i with | zero=>rfl | succ i=>omega
  · intro i hi
    cases i with
    | zero=>rfl
    | succ i=>cases i with | zero=>rfl | succ i=>omega

theorem factor_trimZ (n d : Nat) (W Z : List Bool) :
    FactorCheck n d W (trim Z) ↔ FactorCheck n d W Z := by
  simp only [FactorCheck,ATG.FiveBoundedRecord.Full,FactorPositive,FactorShape,FactorSteps,FactorLocal,
    ATG.FiveBoundedRecord.R,ATG.FiveBoundedRecord.Q,ATG.FiveBoundedRecord.A,
    ATG.FiveBoundedRecord.Cell,trim_bit]

/-- All actual binary words correspond to the ordinary canonical bit sets;
normalizing trailing false bits cannot hide a factor certificate. -/
theorem binary_factor_quantifier (N D W P : Nat) :
    (∀ Z : Nat, ¬ BinaryPVFOL.Holds standardStructure ![Z,W,P,D,N] FactorBody) ↔
      ∀ Z : List Bool, ¬ FactorCheck N.size D.size W.bits Z := by
  constructor
  · intro h Z hz
    let k := decodeBits (trim Z)
    have hk : k.bits=trim Z := decode_canon_bits _ (trim_canon _)
    apply h k
    apply (factor_body_standard N D W P k).mpr
    rw [hk]
    exact (factor_trimZ _ _ _ _).mpr hz
  · intro h Z hz
    exact h Z.bits ((factor_body_standard _ _ _ _ _).mp hz)

/-- Exact ordinary semantics of the actual binary PV field-body formula.
The quantifier over factor records is not merely one sound test: it
is equivalent to irreducibility by C1079's factor completeness. -/
theorem field_body_standard (N D W P : Nat) :
    BinaryPVFOL.Holds standardStructure ![W,P,D,N] FieldBody ↔
      GeoCheck N.size D.size W.bits P.bits ∧
      Irreducible (flatModulus D.size W.bits) := by
  change (BinaryPVFOL.Holds standardStructure ![W,P,D,N] GeoBody ∧
    (∀ Z:Nat, ¬ BinaryPVFOL.Holds standardStructure
      (extend Z (![W,P,D,N] : Env standardStructure 4)) FactorBody)) ↔ _
  have he (Z:Nat) :
      (extend Z (![W,P,D,N] : Env standardStructure 4))=![Z,W,P,D,N] := by rfl
  simp only [he,geo_body_standard,binary_factor_quantifier]
  constructor
  · rintro ⟨h,hf⟩
    exact ⟨h,(no_factor_iff_irreducible h).mp hf⟩
  · rintro ⟨h,hf⟩
    exact ⟨h,(no_factor_iff_irreducible h).mpr hf⟩

/-- A checked ordinary binary certificate requires exponentially many
physically stored bits in W. The size is the binary length, not W's
arithmetic value and not a separately supplied unary degree alone. -/
theorem geo_binary_stored_lower (N D W P : Nat)
    (h : BinaryPVFOL.Holds standardStructure ![W,P,D,N] GeoBody) :
    2^(N.size+1)<W.size := by
  rw [←Nat.size_eq_bits_len W]
  exact geo_stored_size ((geo_body_standard N D W P).mp h)

theorem field_binary_stored_lower (N D W P : Nat)
    (h : BinaryPVFOL.Holds standardStructure ![W,P,D,N] FieldBody) :
    2^(N.size+1)<W.size := by
  rw [←Nat.size_eq_bits_len W]
  exact geo_stored_size ((field_body_standard N D W P).mp h).1

theorem field_binary_minimal_degree_witness (N : Nat) :
    ∃ D W P : Nat, D.size=2^(N.size+1) ∧
      BinaryPVFOL.Holds standardStructure ![W,P,D,N] FieldBody := by
  let n := N.size
  let d := 2^(n+1)
  let X := standardW n
  let Y := pointWord n d X
  let W := decodeBits (trim X)
  let P := decodeBits (trim Y)
  have hW : W.bits=trim X := decode_canon_bits _ (trim_canon _)
  have hP : P.bits=trim Y := decode_canon_bits _ (trim_canon _)
  obtain ⟨D,hD⟩ := stdSize_onto d
  have hg := standard_genuine_flat_point n
  refine ⟨D,W,P,hD,(field_body_standard N D W P).mpr ?_⟩
  rw [hD,hW,hP]
  refine ⟨(geo_trim _ _ _ _).mpr hg.1,?_⟩
  have he : flatModulus d (trim X)=flatModulus d X := by
    ext j
    unfold flatModulus
    rw [ATG.FiveBoundedRecord.coeff_polyOf,ATG.FiveBoundedRecord.coeff_polyOf]
    by_cases hj : j≤d
    · rw [if_pos hj,if_pos hj]
      have hstd : GeoCheck n d X Y := hg.1
      have ht := (geo_trim n d X Y).mpr hstd
      have hspec := ATG.FiveBoundedRecord.read_spec hstd.1
        (t:=2) (i:=0) (j:=j) (k:=0) (by omega) (by omega) (by omega) (by omega)
      have hmk : ATG.FiveBoundedRecord.F X j (ATG.FiveBoundedRecord.readCell X 2 0 j 0) :=
        (hspec.2 _ hspec.1).mpr rfl
      have hmt : ATG.FiveBoundedRecord.F (trim X) j (ATG.FiveBoundedRecord.readCell X 2 0 j 0) := by
        simpa [ATG.FiveBoundedRecord.F,ATG.FiveBoundedRecord.Cell,trim_bit] using hmk
      exact ATG.FiveBoundedRecord.mark_value ht.1 (by omega : 2≤3) (by omega : 0≤n+1)
        (by omega : j≤d+d) (by omega : 0≤d+d+1) hspec.1 hmt
    · rw [if_neg hj,if_neg hj]
  rw [he]
  exact hg.2

#print axioms geo_binary_shape
#print axioms field_binary_shape
#print axioms source_geo_closed
#print axioms source_field_closed
#print axioms geo_body_standard
#print axioms factor_body_standard
#print axioms factor_trimZ
#print axioms binary_factor_quantifier
#print axioms field_body_standard
#print axioms geo_binary_stored_lower
#print axioms field_binary_stored_lower
#print axioms field_binary_minimal_degree_witness
end
end ATG.PaperIVLocal1080
