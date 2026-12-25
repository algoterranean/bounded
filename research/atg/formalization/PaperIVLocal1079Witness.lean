import PaperIVLocal1079Syntax

namespace ATG.PaperIVLocal1079
open ATG.FiveBoundedRecord ATG.FivePowerQuotient Polynomial
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

/-- Literal second-factor numerator and both unit-pivot coefficient arrays,
computed from the checked first-factor coefficients; no implicit root. -/
def pointData (W : List Bool) : WireData := fun t i j _ =>
  if t=0 then rVal W i j else if t=1 ∨ t=2 then
    if j=0 then 1 else 0
  else 0

def pointWord (n d : Nat) (W : List Bool) : List Bool :=
  encode n d (pointData W)

theorem point_copies {n d : Nat} {W : List Bool} (h : Check n d W) :
    Copies n d W (pointWord n d W) := by
  intro i hi j hj v hv
  have hspec := read_spec h.1 (t:=0) (i:=i) (j:=j) (k:=0)
    (by omega) (by omega) hj (by omega)
  have hf : (rVal W i j).val = readCell W 0 i j 0 := by
    unfold rVal
    exact ZMod.val_natCast_of_lt (by omega)
  unfold pointWord R
  rw [encode_cell (by omega : 0≤3) (by omega : i≤n+1) hj (by omega) hv]
  simpa [pointData,hf] using hspec.2 v hv

theorem point_pivots (n d : Nat) (W : List Bool) :
    Pivots n d (pointWord n d W) := by
  intro i hi j hj
  constructor
  · intro he
    subst j
    unfold pointWord
    constructor <;> apply encode_value (by omega) (by omega : i≤n+1) (by omega) (by omega) (by omega) <;>
      simp [pointData]
  · intro hj'
    unfold pointWord
    constructor <;> apply encode_value (by omega) (by omega : i≤n+1) hj (by omega) (by omega) <;>
      simp [pointData,show j≠0 by omega]

theorem lift_original_check {n d : Nat} {W : List Bool} (h : Check n d W) :
    GeoCheck n d W (pointWord n d W) := by
  have hcopy := point_copies h
  refine ⟨h.1,h.2.1,h.2.2.1,encoded_full _ _ _,hcopy,point_pivots _ _ _,?_⟩
  intro i hi j hj
  obtain ⟨h0,hf,hs⟩ := h.2.2.2 i hi j hj
  refine ⟨h0,hf,?_⟩
  intro k hk l hl he
  obtain ⟨a,ha,b,hb,c,hc,e,he',u,hu,v,hv,hA,hB,hC,hE,hU,hV,hm⟩ := hs k hk l hl he
  exact ⟨a,ha,b,hb,c,hc,e,he',u,hu,v,hv,hA,
    (hcopy i hi l (hl.trans hj) b hb).mp hB,hC,hE,hU,hV,hm⟩

theorem geo_standard_witness (n : Nat) : ∃ d W P, GeoCheck n d W P := by
  obtain ⟨d,W,h⟩ := standard_check_witness n
  exact ⟨d,W,pointWord n d W,lift_original_check h⟩

theorem geo_trim (n d : Nat) (W P : List Bool) :
    GeoCheck n d (ATG.CanonicalStrings.trim W) (ATG.CanonicalStrings.trim P) ↔ GeoCheck n d W P := by
  simp only [GeoCheck,Full,Shape,Terminal,Copies,Pivots,GeoSteps,GeoLocal,Cell,R,Q,F,A,
    ATG.CanonicalStrings.trim_bit]

#print axioms point_copies
#print axioms point_pivots
#print axioms lift_original_check
#print axioms geo_standard_witness
#print axioms geo_trim
end
end ATG.PaperIVLocal1079
