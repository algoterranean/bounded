import PaperIIFirstOrderHull
import Mathlib.Tactic.FinCases
/-! Realization of the conventional totality assertion in the actual
tagged first-order substructure, with the exact native terminal relation.
Every existential witness is an element of the represented source hull. -/
namespace ATG.PaperII.ActualTotalModel
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull ATG.PaperII.FirstOrderHull
open ATG.PaperII.DynamicLCC
open FirstOrder FirstOrder.Language FirstOrder.Language.Structure Filter
open scoped FirstOrder
noncomputable section
abbrev Bits := PaperI.Native.Bits

def rawRel (x : Fin 1→Val) : Prop := match x 0 with | .inr _=>True | .inl _=>False
def posRel (x : Fin 1→Val) : Prop := match x 0 with | .inl n=>0<n | .inr _=>False
def validRel (x : Fin 1→Val) : Prop := match x 0 with
  | .inr w=>∃ A,parseMarked .decision w=some A
  | .inl _=>False
def verifyRel (x : Fin 2→Val) : Prop := match x 0,x 1 with
  | .inr F,.inr a=>rawV F a=true
  | _,_=>False

def verdictRel (b : Bool) (x : Fin 6→Val) : Prop :=
  match x 0,x 1,x 2,x 3,x 4,x 5 with
  | .inr E,.inl d,.inr F,.inl t,.inr z,.inr w=>
    ∃ A,parseMarked .decision E=some A ∧ NativeVerdict A d F t z w b
  | _,_,_,_,_,_=>False

variable (S : Signature) (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g)
abbrev H := Hull S U g cl

def rawName (f : Bits→Bits) (hf : Represented U g f) : H S U g cl :=
  ofRep S U g cl (fun x=>Sum.inr (f x)) (repval_raw U g f hf)
def natName (f : Bits→Nat) (hf : RepresentedNat U g f) : H S U g cl :=
  ofRep S U g cl (fun x=>Sum.inl (f x)) (repval_nat U g f hf)

def RawM (x : H S U g cl) : Prop := RelMap (L:=Lang S) rawRel ![x]
def PosM (x : H S U g cl) : Prop := RelMap (L:=Lang S) posRel ![x]
def ValidM (x : H S U g cl) : Prop := RelMap (L:=Lang S) validRel ![x]
def VerifyM (x a : H S U g cl) : Prop := RelMap (L:=Lang S) verifyRel ![x,a]
def VerdictM (b : Bool) (A d F t z w : H S U g cl) : Prop :=
  RelMap (L:=Lang S) (verdictRel b) ![A,d,F,t,z,w]
def SATM (F : H S U g cl) : Prop := ∃ a,VerifyM S U g cl F a

theorem relation_rep (S : Signature) (U : Large Bits) (g : Nat→Routine) (cl : OpClosed S U g)
    {k : Nat} (r : (Fin k→Val)→Prop) (v : Fin k→H S U g cl) (f : Fin k→Bits→Val)
    (he:∀ j,(v j).1=seq U (f j)) :
    RelMap (L:=Lang S) r v ↔ U.mem (fun x=>r (fun j=>f j x)) := by
  change RelMap (L:=Lang S) r (fun j=>(v j).1) ↔ _
  rw [show (fun j=>(v j).1)=(fun j=>seq U (f j)) from funext he]
  have hr : RelMap (L:=Lang S) r (fun j=>seq U (f j)) ↔ (∀ᶠ x in (ultra U : Filter Bits),r (fun j=>f j x)) := by
    apply relMap_quotient_mk'
  exact hr.trans (ultra_exact U _)

theorem tagged_cases (a : H S U g cl) :
    (∃ f hf,rawName S U g cl f hf=a) ∨ (∃ n hn,natName S U g cl n hn=a) := by
  obtain ⟨f,hf,rfl⟩:=rep_exists S U g cl a
  rcases hf with ⟨w,hw,he⟩|⟨n,hn,he⟩
  · exact Or.inl ⟨w,hw,Subtype.ext ((seq_eq U f _).mpr he).symm⟩
  · exact Or.inr ⟨n,hn,Subtype.ext ((seq_eq U f _).mpr he).symm⟩

theorem raw_name (f : Bits→Bits) (hf : Represented U g f) :
    RawM S U g cl (rawName S U g cl f hf) := by
  unfold RawM
  apply (relation_rep S U g cl rawRel _ ![fun x=>Sum.inr (f x)] (by intro j; fin_cases j; rfl)).mpr
  exact U.whole

theorem nat_not_raw (f : Bits→Nat) (hf : RepresentedNat U g f) :
    ¬RawM S U g cl (natName S U g cl f hf) := by
  intro h
  unfold RawM at h
  exact U.proper ((relation_rep S U g cl rawRel ![natName S U g cl f hf] ![fun x=>Sum.inl (f x)] (by intro j; fin_cases j; rfl)).mp h)

theorem raw_rep (a : H S U g cl) (h : RawM S U g cl a) :
    ∃ f hf,rawName S U g cl f hf=a := by
  rcases tagged_cases S U g cl a with hr | ⟨n,hn,rfl⟩
  · exact hr
  · exact False.elim (nat_not_raw S U g cl n hn h)

theorem pos_name (f : Bits→Nat) (hf : RepresentedNat U g f) :
    PosM S U g cl (natName S U g cl f hf) ↔ U.mem (fun x=>0<f x) := by
  unfold PosM
  exact relation_rep S U g cl posRel _ ![fun x=>Sum.inl (f x)] (by intro j; fin_cases j; rfl)

theorem valid_name (A : Bits→Code) (hA:Represented U g (fun x=>markedCode .decision (A x)))
    (hl:U.mem (fun x=>Legal .decision (A x))) :
    ValidM S U g cl (rawName S U g cl (fun x=>markedCode .decision (A x)) hA) := by
  unfold ValidM
  apply (relation_rep S U g cl validRel _ ![fun x=>Sum.inr (markedCode .decision (A x))]
    (by intro j; fin_cases j; rfl)).mpr
  exact U.mono (fun x hx=>⟨A x,serialize_exact _ _ hx⟩) hl

theorem verify_name (F a : Bits→Bits) (hF:Represented U g F) (ha:Represented U g a) :
    VerifyM S U g cl (rawName S U g cl F hF) (rawName S U g cl a ha) ↔
    U.mem (fun x=>rawV (F x) (a x)=true) := by
  unfold VerifyM
  exact relation_rep S U g cl verifyRel _ ![fun x=>Sum.inr (F x),fun x=>Sum.inr (a x)]
    (by intro j; fin_cases j <;> rfl)

theorem verify_nat_false (F : Bits→Bits) (a : Bits→Nat) (hF:Represented U g F) (ha:RepresentedNat U g a) :
    ¬VerifyM S U g cl (rawName S U g cl F hF) (natName S U g cl a ha) := by
  intro h
  unfold VerifyM at h
  exact U.proper ((relation_rep S U g cl verifyRel ![rawName S U g cl F hF,natName S U g cl a ha] ![fun x=>Sum.inr (F x),fun x=>Sum.inl (a x)]
    (by intro j; fin_cases j <;> rfl)).mp h)

theorem sat_name (F : Bits→Bits) (hF:Represented U g F) :
    SATM S U g cl (rawName S U g cl F hF) ↔ HullSAT U g F := by
  constructor
  · rintro ⟨a,ha⟩
    rcases tagged_cases S U g cl a with ⟨w,hw,rfl⟩|⟨n,hn,rfl⟩
    · exact ⟨w,hw,(verify_name S U g cl F w hF hw).mp ha⟩
    · exact False.elim (verify_nat_false S U g cl F n hF hn ha)
  · rintro ⟨a,ha,hv⟩
    exact ⟨rawName S U g cl a ha,(verify_name S U g cl F a hF ha).mpr hv⟩

theorem verdict_name (A : Bits→Code) (d : Bits→Nat) (F : Bits→Bits)
    (t : Bits→Nat) (z w : Bits→Bits) (b : Bool)
    (hA:Represented U g (fun x=>markedCode .decision (A x)))
    (hd:RepresentedNat U g d) (hF:Represented U g F)
    (ht:RepresentedNat U g t) (hz:Represented U g z) (hw:Represented U g w)
    (hl:U.mem (fun x=>Legal .decision (A x))) :
    VerdictM S U g cl b (rawName S U g cl _ hA) (natName S U g cl d hd)
      (rawName S U g cl F hF) (natName S U g cl t ht) (rawName S U g cl z hz) (rawName S U g cl w hw) ↔
      U.mem (fun x=>NativeVerdict (A x) (d x) (F x) (t x) (z x) (w x) b) := by
  unfold VerdictM
  rw [relation_rep S U g cl (verdictRel b) _ ![fun x=>Sum.inr (markedCode .decision (A x)),
    fun x=>Sum.inl (d x),fun x=>Sum.inr (F x),fun x=>Sum.inl (t x),fun x=>Sum.inr (z x),
    fun x=>Sum.inr (w x)] (by intro j; fin_cases j <;> rfl)]
  constructor
  · intro h
    apply U.mono _ (U.inter hl h)
    intro x hx
    change Legal .decision (A x) ∧ (∃ A',parseMarked .decision (markedCode .decision (A x))=some A' ∧
      NativeVerdict A' (d x) (F x) (t x) (z x) (w x) b) at hx
    obtain ⟨hl,A',he,hv⟩:=hx
    rw [serialize_exact _ _ hl] at he
    cases he
    exact hv
  · intro h
    apply U.mono _ (U.inter hl h)
    intro x hx
    exact ⟨A x,serialize_exact _ _ hx.1,hx.2⟩

def TotalM : Prop :=
  ∃ A d : H S U g cl, ValidM S U g cl A ∧ PosM S U g cl d ∧
    ∀ F : H S U g cl,RawM S U g cl F →
      ∃ t z w : H S U g cl,
      (VerdictM S U g cl true A d F t z w ∧ SATM S U g cl F) ∨
      (VerdictM S U g cl false A d F t z w ∧ ¬SATM S U g cl F)

theorem actual_model_total (h:HullTotal U g) : TotalM S U g cl := by
  obtain ⟨A,d,hA,hd,hl,hp,h⟩:=h
  let a:=rawName S U g cl (fun x=>markedCode .decision (A x)) hA
  let e:=natName S U g cl d hd
  refine ⟨a,e,valid_name S U g cl A hA hl,(pos_name S U g cl d hd).mpr hp,?_⟩
  intro F hF
  obtain ⟨f,hf,rfl⟩:=raw_rep S U g cl F hF
  obtain ⟨t,z,w,b,ht,hz,hw,hv,hb⟩:=h f hf
  refine ⟨natName S U g cl t ht,rawName S U g cl z hz,rawName S U g cl w hw,?_⟩
  have hh:VerdictM S U g cl b a e (rawName S U g cl f hf)
      (natName S U g cl t ht) (rawName S U g cl z hz) (rawName S U g cl w hw):=
    (verdict_name S U g cl A d f t z w b hA hd hf ht hz hw hl).mpr hv
  have hb':b=true ↔ SATM S U g cl (rawName S U g cl f hf):=
    hb.trans (sat_name S U g cl f hf).symm
  cases b
  · exact Or.inr ⟨hh,fun hsat=>by have := hb'.mpr hsat; contradiction⟩
  · exact Or.inl ⟨hh,hb'.mp rfl⟩

theorem source_model_total (P : Problem) (cc : CanonicalClosure P)
    (cl' : OpClosed S P.U P.g) :
    TotalM S P.U P.g cl' := actual_model_total S P.U P.g cl' (saturated_total P cc)

#print axioms relation_rep
#print axioms tagged_cases
#print axioms raw_name
#print axioms nat_not_raw
#print axioms raw_rep
#print axioms pos_name
#print axioms valid_name
#print axioms verify_name
#print axioms verify_nat_false
#print axioms sat_name
#print axioms verdict_name
#print axioms actual_model_total
#print axioms source_model_total
end
end ATG.PaperII.ActualTotalModel
