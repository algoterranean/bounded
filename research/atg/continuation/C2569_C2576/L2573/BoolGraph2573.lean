import ScanMeaning2573
namespace ATG.PAResearch.L2573
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open Arithmetic (feval beta push)
variable (A:Arithmetic) (P:ModelsPA A)
local notation "C0" => core_of_literal_PA A P
local notation "E" => expanded A C0
local notation "H" => expanded_base A C0

def BoolRel (y:A.α) (p:Prop):Prop := (p∧y=oneA A)∨(¬p∧y=A.zero)

theorem boolRel_total (p:Prop):∃y,BoolRel A y p := by
  classical
  by_cases h:p
  · exact ⟨oneA A,Or.inl ⟨h,rfl⟩⟩
  · exact ⟨A.zero,Or.inr ⟨h,rfl⟩⟩

theorem boolRel_unique (y z:A.α) (p:Prop) (h:BoolRel A y p) (h':BoolRel A z p):y=z:=by
  rcases h with ⟨h,rfl⟩|⟨h,rfl⟩ <;> rcases h' with ⟨h',rfl⟩|⟨h',rfl⟩
  · rfl
  · exact False.elim (h' h)
  · exact False.elim (h h')
  · rfl

include P in
theorem boolRel_one (y:A.α) (p:Prop) (h:BoolRel A y p):y=oneA A↔p:=by
  rcases h with ⟨hp,rfl⟩|⟨hn,rfl⟩
  · exact ⟨fun _=>hp,fun _=>rfl⟩
  · exact ⟨fun h=>False.elim ((C0).noZero A.zero h.symm),fun h=>False.elim (hn h)⟩

theorem boolRel_congr (y:A.α) {p q:Prop} (h:p↔q):BoolRel A y p↔BoolRel A y q:=by rw [propext h]

def boolD (o:PATerm) (p:DFormula):DFormula :=
  dor (dand p (.eq o (.succ .zero))) (dand (.neg p) (.eq o .zero))

include P in
theorem boolD_eval (ρ:A.Env) (o:PATerm) (p:DFormula):
    feval E ρ (boolD o p)↔BoolRel A (Arithmetic.teval E ρ o) (feval E ρ p) := by
  unfold boolD BoolRel
  simp only [Arithmetic.dor_eval,Arithmetic.dand_eval]
  rfl

-- A certified deterministic scan of an arbitrary child Boolean graph;
-- exact mathematical meaning proved from independent numerical recurrence.
theorem scan_bool_eval (f:DFormula) (ρ:A.Env) (k y:A.α) (p:A.α→Prop)
    (spec:∀i v,feval E (push v (push i ρ)) f↔BoolRel A v (p i)):
    feval E (push y (push k ρ)) (scanGraphD f) ↔
      BoolRel A y (∃j,ltP A j k∧p j) := by
  have ht:∀i:A.α,∃v,feval E (push v (push i ρ)) f:=by
    intro i;obtain ⟨v,hv⟩:=boolRel_total A (p i)
    exact ⟨v,(spec i v).mpr hv⟩
  have hu:∀i v w,feval E (push v (push i ρ)) f→feval E (push w (push i ρ)) f→v=w:=
    fun i v w hv hw=>boolRel_unique A v w _ ((spec i v).mp hv) ((spec i w).mp hw)
  have hmeaning (a c:A.α) (h:ScanHist A P f ρ k a c):
      BoolRel A (beta E a c k) (∃j,ltP A j k∧p j) := by
    have hm:=scan_meaning A P f ρ hu k a c h
    have he (j:A.α):feval E (push (oneA A) (push j ρ)) f↔p j:=by
      rw [spec]
      constructor
      · intro h;exact (boolRel_one A P _ _ h).mp rfl
      · exact fun h=>Or.inl ⟨h,rfl⟩
    simp only [he] at hm
    rcases scan_boolean A P f ρ k a c h with h0|h1
    · exact Or.inr ⟨fun hp=>(C0).noZero A.zero ((hm.mpr hp).symm.trans h0),h0⟩
    · exact Or.inl ⟨hm.mp h1,h1⟩
  rw [scanGraphD_eval A P]
  constructor
  · rintro ⟨a,c,h,hy⟩
    rw [hy]; exact hmeaning a c h
  · intro hb
    obtain ⟨a,c,h⟩:=scan_exists A P f ρ ht k
    exact ⟨a,c,h,boolRel_unique A _ _ _ hb (hmeaning a c h)⟩

#print axioms scan_bool_eval
end ATG.PAResearch.L2573
