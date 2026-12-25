import FiveRecordConsequences
import PaperIVLocal1078ThreeInput

/-! Actual bounded old-language point-certificate checker for the normalized
3-local tame family. The first coefficient table W contains the first
factor's u coordinates, the monic modulus and multiplication quotient/
accumulator rows. A distinct physically supplied table P contains the
second factor's u and BOTH v coordinates. Copy rows and unit pivots are
checked; multiplication reads both distinct factor rows. -/
namespace ATG.PaperIVLocal1079
open ATG.TwoSorted ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.FiveBoundedRecord

namespace Syn
open PaperI.NativeFormula
open ATG.FiveBoundedRecord.Syn (N D DD addr R Q F A sameMod full shape terminal)

def pmark (t i j k v : E) : P := fun z => .bit (pairT (addr t i j k z) (v z)) 1
def Y (i j v : E) : P := pmark zero i j zero v
def VX (i j v : E) : P := pmark one i j zero v
def VY (i j v : E) : P := pmark (numeral 2) i j zero v

def pfull : P := all (numeral 3) fun t=>all (succ N) fun i=>all DD fun j=>all (succ DD) fun k=>
  existsN (numeral 4) fun v=>all (numeral 4) fun w=>iff (pmark t i j k w) (eq w v)

def copies : P := all N fun i=>all DD fun j=>all (numeral 4) fun v=>iff (R i j v) (Y i j v)

def pivots : P := all N fun i=>all DD fun j=>and
  (imp (eq j zero) (and (VX i j one) (VY i j one)))
  (imp (lt zero j) (and (VX i j zero) (VY i j zero)))

def localStep (i j k l : E) : P :=
  existsN (numeral 4) fun a=>existsN (numeral 4) fun b=>
  existsN (numeral 4) fun c=>existsN (numeral 4) fun e=>
  existsN (numeral 4) fun u=>existsN (numeral 4) fun v=>
    and (R i k a) (and (Y i l b) (and (Q i k c) (and (F l e)
       (and (A i j k u) (and (A i j (succ k) v)
         (sameMod (add u (mul a b)) (add v (mul c e))))))))

def steps : P := all N fun i=>all DD fun j=>and (A i j zero zero)
  (and (existsN (numeral 4) fun v=>and (A i j (succ j) v) (R (succ i) j v))
    (all j fun k=>all j fun l=>imp (eq (add k l) j) (localStep i j k l)))

def check : Formula := and full (and shape (and terminal
  (and pfull (and copies (and pivots steps))))) 0
end Syn

def Pivots (n d : Nat) (P : List Bool) : Prop :=
  ∀ i≤n, ∀ j≤d+d,
    (j=0 → Cell P 1 i j 0 1 ∧ Cell P 2 i j 0 1) ∧
    (0<j → Cell P 1 i j 0 0 ∧ Cell P 2 i j 0 0)

def Copies (n d : Nat) (W P : List Bool) : Prop :=
  ∀ i≤n, ∀ j≤d+d, ∀ v≤4, R W i j v ↔ R P i j v

def GeoLocal (W P : List Bool) (i j k l : Nat) : Prop :=
  ∃ a≤4, ∃ b≤4, ∃ c≤4, ∃ e≤4, ∃ u≤4, ∃ v≤4,
    R W i k a ∧ R P i l b ∧ Q W i k c ∧ F W l e ∧
    A W i j k u ∧ A W i j (k+1) v ∧ SameMod (u+a*b) (v+c*e)

def GeoSteps (n d : Nat) (W P : List Bool) : Prop :=
  ∀ i≤n, ∀ j≤d+d, A W i j 0 0 ∧
    (∃ v≤4, A W i j (j+1) v ∧ R W (i+1) j v) ∧
    ∀ k≤j, ∀ l≤j, k+l=j → GeoLocal W P i j k l

def GeoCheck (n d : Nat) (W P : List Bool) : Prop :=
  Full n d W ∧ Shape n d W ∧ Terminal n d W ∧ Full n d P ∧
  Copies n d W P ∧ Pivots n d P ∧ GeoSteps n d W P

def geoSEnv (W P : List Bool) : SEnv stdModel := fun j=>if j=0 then W else P

set_option maxRecDepth 3000 in
set_option maxHeartbeats 3000000 in
theorem geo_formula_standard (n d : Nat) (W P : List Bool) :
    Eval stdModel (env n d) (geoSEnv W P) Syn.check ↔ GeoCheck n d W P := by
  unfold Syn.check Syn.pfull Syn.copies Syn.pivots Syn.steps Syn.localStep
    Syn.Y Syn.VX Syn.VY Syn.pmark GeoCheck Copies Pivots GeoSteps GeoLocal
    ATG.FiveBoundedRecord.Syn.full ATG.FiveBoundedRecord.Syn.shape
    ATG.FiveBoundedRecord.Syn.terminal ATG.FiveBoundedRecord.Syn.sameMod
    ATG.FiveBoundedRecord.Syn.R ATG.FiveBoundedRecord.Syn.Q
    ATG.FiveBoundedRecord.Syn.F ATG.FiveBoundedRecord.Syn.A
    ATG.FiveBoundedRecord.Syn.mark ATG.FiveBoundedRecord.Syn.addr
    ATG.FiveBoundedRecord.Syn.N ATG.FiveBoundedRecord.Syn.DD ATG.FiveBoundedRecord.Syn.D
    Full Shape Terminal SameMod R Q F A Cell addrN
  simp only [PaperI.NativeFormula.and,PaperI.NativeFormula.all,PaperI.NativeFormula.existsN,
    PaperI.NativeFormula.iff,PaperI.NativeFormula.imp,PaperI.NativeFormula.lt,
    PaperI.NativeFormula.le,PaperI.NativeFormula.eq,PaperI.NativeFormula.free,
    PaperI.NativeFormula.succ,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,PaperI.NativeFormula.numeral,Eval,eval_pair]
  simp [evalTerm,stdModel,push,env,geoSEnv,PaperI.NativeFormula.natTerm,Nat.lt_iff_le_and_ne]
  simp only [iff_iff_implies_and_implies]

theorem geo_to_original {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P) :
    Check n d W := by
  refine ⟨h.1,h.2.1,h.2.2.1,?_⟩
  intro i hi j hj
  obtain ⟨h0,hf,hs⟩ := h.2.2.2.2.2.2 i hi j hj
  refine ⟨h0,hf,?_⟩
  intro k hk l hl he
  obtain ⟨a,ha,b,hb,c,hc,e,he',u,hu,v,hv,hA,hB,hC,hE,hU,hV,hm⟩ := hs k hk l hl he
  exact ⟨a,ha,b,hb,c,hc,e,he',u,hu,v,hv,hA,
    (h.2.2.2.2.1 i hi l (hl.trans hj) b hb).mpr hB,hC,hE,hU,hV,hm⟩

theorem geo_degree_lower {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P) :
    2^(n+1)≤d := check_degree_lower (geo_to_original h)

theorem geo_stored_size {n d : Nat} {W P : List Bool} (h : GeoCheck n d W P) :
    2^(n+1)<W.length := by
  exact ATG.FiveBoundedRecord.check_stored_size (geo_to_original h)

#print axioms geo_formula_standard
#print axioms geo_to_original
#print axioms geo_degree_lower
#print axioms geo_stored_size
end ATG.PaperIVLocal1079
