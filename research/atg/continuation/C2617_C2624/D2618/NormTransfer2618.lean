import ProjInstr2618
import CompactLocal
namespace D2618
open ATG.BinaryPVCut ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open D2554.Formed D2554.Literal D2562 D2586 D2602 D2610
noncomputable section
set_option maxHeartbeats 3000000

-- Fixed context: i,p,r,s,raw. No existential statement is transferred
-- to an arbitrary model. The literal universal-open equation names
-- the witness using an actual formed Code.
def uTerm : Term 5:=.app projectionCode ![.var 0,.var 2,.var 3]
def normalizationOpen : OpenFormula 5:=
  .imp (.eq (.app sourceStep ![.var 0,.var 1,.var 2,.var 3,.var 4]) one)
    (.and (.le (succ uTerm) (instrCap (.var 3)))
      (.and (.le (succ (.var 2)) (qTerm (.var 3) one))
        (.eq (.app genRow ![.var 0,.var 1,uTerm,.var 3,.var 4]) (.var 2))))
def normalizationForm : Form 5:=embedOpen normalizationOpen

def projM (M:Structure)(i r s:M.Carrier):M.Carrier:=
  M.func projectionCode ![i,r,s]

def NormLaw (M:Structure):Prop:=∀ e:Env M 5,Holds M e normalizationForm

theorem normalization_sem (M:Structure)(i p r s raw:M.Carrier):
    Holds M ![i,p,r,s,raw] normalizationForm ↔
    (acceptM M raw s i p r →
      M.le (sucM M (projM M i r s)) (instrCapM M s) ∧
      M.le (sucM M r) (quotaM M s (oneVal M)) ∧
      genM M raw s i p (projM M i r s)=r):=by
  unfold normalizationForm normalizationOpen
  simp only [embedOpen,Holds,suc_value,instrCap_value,quota_value,app5_value,one_value,acceptM,
    projM,uTerm,genM]
  have hproj:value M (.app projectionCode ![.var 0,.var 2,.var 3]) ![i,p,r,s,raw]=M.func projectionCode ![i,r,s]:=by
    change M.func projectionCode _=_
    congr 1
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>rw [Fin.eq_zero j];rfl
  rw [hproj]
  rfl

theorem instrCap_standard (s:Nat):instrCapM standardStructure s=(B s)^4:=by
  unfold instrCapM
  rw [standard_value,quota_exact,frame_exact,←size_bits]
  change (2^(4*s.size))^((8:Nat).size)=(2^(4*s.size))^4
  have h : (8:Nat).size = 4 := by change (2^3:Nat).size = 4; rw [Nat.size_pow]
  rw [h]

theorem standard_normalization_law:NormLaw standardStructure:=by
  intro e
  let i:=e 0;let p:=e 1;let r:=e 2;let s:=e 3;let raw:=e 4
  have he:e=![i,p,r,s,raw]:=by
    funext j
    cases j using Fin.cases with
    | zero=>rfl
    | succ j=>cases j using Fin.cases with
      | zero=>rfl
      | succ j=>cases j using Fin.cases with
        | zero=>rfl
        | succ j=>cases j using Fin.cases with
          | zero=>rfl
          | succ j=>rw [Fin.eq_zero j];rfl
  rw [he,normalization_sem]
  intro H
  change evalCode sourceStep ![i,p,r,s,raw]=1 at H
  obtain ⟨hu,hr,hgen⟩:=source_open_normalization i p r s raw H
  change Nat.succ (evalCode projectionCode ![i,r,s]) ≤ instrCapM standardStructure s ∧
    Nat.succ r ≤ quotaM standardStructure s (1:Nat) ∧
    evalCode genRow ![i,p,evalCode projectionCode ![i,r,s],s,raw]=r
  rw [instrCap_standard,quota_std,Nat.size_one,pow_one]
  exact ⟨Nat.succ_le_of_lt hu,Nat.succ_le_of_lt hr,hgen⟩

-- Exact equivalence for ANY model validating the one concrete
-- universal-open normalization law, not only standard arithmetic.
theorem model_compact_equiv (M:Structure)(N:NormLaw M)
    (i p s raw:M.Carrier):
    (∃ r:M.Carrier,M.le (sucM M r) (quotaM M s (oneVal M)) ∧
      acceptM M raw s i p r) ↔ compactWitness M raw s i p:=by
  constructor
  · rintro ⟨r,_,hr⟩
    obtain ⟨hu,hw,he⟩:=(normalization_sem M i p r s raw).mp (N ![i,p,r,s,raw]) hr
    exact ⟨projM M i r s,hu,he.symm ▸ hw,he.symm ▸ hr⟩
  · rintro ⟨u,_,hw,hr⟩
    exact ⟨genM M raw s i p u,hw,hr⟩

theorem local_compact_equiv (M:Structure)(N:NormLaw M)(raw s t:M.Carrier):
    LocalSource M raw s t ↔ CompactSource M raw s t:=by
  constructor
  · intro H x p hx hg hc
    exact (compactForm_sem M _ _ _ _).mpr
      ((model_compact_equiv M N _ _ _ _).mp (H x p hx hg hc))
  · exact compact_to_local M raw s t

-- The historical binary cut is a concrete instance of the transfer
-- theorem, with the actual function symbol evaluated by cutCode.
theorem actual_cut_normalization : NormLaw cutStructure:=by
  intro e
  apply (cut_open normalizationOpen e).mpr
  exact universal_open_transfer normalizationOpen
    (fun x=>(standard_open normalizationOpen x).mp (standard_normalization_law x)) e

theorem actual_cut_local_equiv (raw s t:cutStructure.Carrier):
    LocalSource cutStructure raw s t ↔ CompactSource cutStructure raw s t:=
  local_compact_equiv cutStructure actual_cut_normalization raw s t

#print axioms actual_cut_normalization
#print axioms actual_cut_local_equiv
#print axioms normalization_sem
#print axioms instrCap_standard
#print axioms standard_normalization_law
#print axioms model_compact_equiv
#print axioms local_compact_equiv
end
end D2618
