import PaperIISaturatedSourceHull
/-! Quotient of the actual saturated representative functions. These
predicate-level quotient facts do not assume an interpretation of all
bounded-arithmetic operations or any native FP compiler theorem. -/
namespace ATG.PaperII.SourceQuotient
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
abbrev Bits := PaperI.Native.Bits

def RepSetoid {α : Type} (U : Large Bits) (P : (Bits→α)→Prop) :
    Setoid {f : Bits→α // P f} where
  r f g := EqU U f.1 g.1
  iseqv := ⟨fun f=>equ_refl U f.1,fun h=>equ_symm U h,fun h1 h2=>equ_trans U h1 h2⟩

abbrev RawRep (U : Large Bits) (g : Nat→Routine) := {f : Bits→Bits // Represented U g f}
abbrev NatRep (U : Large Bits) (g : Nat→Routine) := {f : Bits→Nat // RepresentedNat U g f}
abbrev CodeRep (U : Large Bits) (g : Nat→Routine) :=
  {f : Bits→Code // Represented U g (fun x=>markedCode .decision (f x))}

abbrev RawQuot (U : Large Bits) (g : Nat→Routine) :=
  Quotient (RepSetoid U (Represented U g))
abbrev NatQuot (U : Large Bits) (g : Nat→Routine) :=
  Quotient (RepSetoid U (RepresentedNat U g))
abbrev CodeQuot (U : Large Bits) (g : Nat→Routine) :=
  Quotient (RepSetoid U (fun f : Bits→Code=>Represented U g (fun x=>markedCode .decision (f x))))

def qRaw {U : Large Bits} {g : Nat→Routine} (f : RawRep U g) : RawQuot U g := Quotient.mk _ f
def qNat {U : Large Bits} {g : Nat→Routine} (f : NatRep U g) : NatQuot U g := Quotient.mk _ f
def qCode {U : Large Bits} {g : Nat→Routine} (f : CodeRep U g) : CodeQuot U g := Quotient.mk _ f

theorem raw_class_exact {U : Large Bits} {g : Nat→Routine} (a b : RawRep U g) :
    qRaw a=qRaw b ↔ EqU U a.1 b.1 :=
  ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound h⟩

theorem nat_class_exact {U : Large Bits} {g : Nat→Routine} (a b : NatRep U g) :
    qNat a=qNat b ↔ EqU U a.1 b.1 :=
  ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound h⟩

theorem code_class_exact {U : Large Bits} {g : Nat→Routine} (a b : CodeRep U g) :
    qCode a=qCode b ↔ EqU U a.1 b.1 :=
  ⟨fun h=>Quotient.exact h,fun h=>Quotient.sound h⟩

def QSat {U : Large Bits} {g : Nat→Routine} (F : RawQuot U g) : Prop :=
  Quotient.liftOn F (fun f=>HullSAT U g f.1) (fun _ _ he=>propext (sats_same U g he))

def QVerify {U : Large Bits} {g : Nat→Routine} (F a : RawQuot U g) : Prop :=
  ∃ f c : RawRep U g,qRaw f=F ∧ qRaw c=a ∧ U.mem (fun x=>ATG.PaperII.DynamicLCC.rawV (f.1 x) (c.1 x)=true)

theorem verify_exact {U : Large Bits} {g : Nat→Routine} (F a : RawRep U g) :
    QVerify (qRaw F) (qRaw a) ↔ U.mem (fun x=>ATG.PaperII.DynamicLCC.rawV (F.1 x) (a.1 x)=true) := by
  constructor
  · rintro ⟨f,c,hf,hc,hv⟩
    apply U.mono _ (U.inter ((raw_class_exact _ _).mp hf) (U.inter ((raw_class_exact _ _).mp hc) hv))
    intro x hx
    rw [←hx.1,←hx.2.1]
    exact hx.2.2
  · intro h
    exact ⟨F,a,rfl,rfl,h⟩

theorem sat_exists {U : Large Bits} {g : Nat→Routine} (F : RawQuot U g) :
    QSat F ↔ ∃ a,QVerify F a := by
  induction F using Quotient.inductionOn with
  | _ F =>
    change HullSAT U g F.1 ↔ ∃ a,QVerify (qRaw F) a
    constructor
    · rintro ⟨a,ha,hv⟩
      exact ⟨qRaw ⟨a,ha⟩,(verify_exact F ⟨a,ha⟩).mpr hv⟩
    · rintro ⟨a,hv⟩
      induction a using Quotient.inductionOn with
      | _ a => exact ⟨a.1,a.2,(verify_exact F a).mp hv⟩

def QLegal {U : Large Bits} {g : Nat→Routine} (A : CodeQuot U g) : Prop :=
  ∃ a : CodeRep U g,qCode a=A ∧ U.mem (fun x=>Legal .decision (a.1 x))

def QPos {U : Large Bits} {g : Nat→Routine} (d : NatQuot U g) : Prop :=
  ∃ e : NatRep U g,qNat e=d ∧ U.mem (fun x=>0<e.1 x)

theorem legal_exact {U : Large Bits} {g : Nat→Routine} (A : CodeRep U g) :
    QLegal (qCode A) ↔ U.mem (fun x=>Legal .decision (A.1 x)) := by
  constructor
  · rintro ⟨B,hB,hL⟩
    apply U.mono _ (U.inter ((code_class_exact _ _).mp hB) hL)
    intro x hx
    rw [←hx.1]
    exact hx.2
  · intro h
    exact ⟨A,rfl,h⟩

theorem pos_exact {U : Large Bits} {g : Nat→Routine} (d : NatRep U g) :
    QPos (qNat d) ↔ U.mem (fun x=>0<d.1 x) := by
  constructor
  · rintro ⟨e,he,hp⟩
    apply U.mono _ (U.inter ((nat_class_exact _ _).mp he) hp)
    intro x hx
    rw [←hx.1]
    exact hx.2
  · intro h
    exact ⟨d,rfl,h⟩

def QVerdict {U : Large Bits} {g : Nat→Routine} (A : CodeQuot U g) (d : NatQuot U g)
    (F : RawQuot U g) (t : NatQuot U g) (z w : RawQuot U g) (b : Bool) : Prop :=
  ∃ (a : CodeRep U g) (e : NatRep U g) (f : RawRep U g) (s : NatRep U g) (v c : RawRep U g),
    qCode a=A ∧ qNat e=d ∧ qRaw f=F ∧ qNat s=t ∧ qRaw v=z ∧ qRaw c=w ∧
    U.mem (fun x=>NativeVerdict (a.1 x) (e.1 x) (f.1 x) (s.1 x) (v.1 x) (c.1 x) b)

theorem verdict_exact {U : Large Bits} {g : Nat→Routine} (A : CodeRep U g) (d : NatRep U g)
    (F : RawRep U g) (t : NatRep U g) (z w : RawRep U g) (b : Bool) :
    QVerdict (qCode A) (qNat d) (qRaw F) (qNat t) (qRaw z) (qRaw w) b ↔
      U.mem (fun x=>NativeVerdict (A.1 x) (d.1 x) (F.1 x) (t.1 x) (z.1 x) (w.1 x) b) := by
  constructor
  · rintro ⟨a,e,f,s,v,c,ha,he,hf,hs,hv,hc,hr⟩
    apply U.mono _ (U.inter ((code_class_exact _ _).mp ha)
      (U.inter ((nat_class_exact _ _).mp he) (U.inter ((raw_class_exact _ _).mp hf)
        (U.inter ((nat_class_exact _ _).mp hs) (U.inter ((raw_class_exact _ _).mp hv)
          (U.inter ((raw_class_exact _ _).mp hc) hr))))))
    intro x hx
    obtain ⟨ha,he,hf,hs,hv,hc,hr⟩:=hx
    rw [←ha,←he,←hf,←hs,←hv,←hc]
    exact hr
  · intro h
    exact ⟨A,d,F,t,z,w,rfl,rfl,rfl,rfl,rfl,rfl,h⟩

def QuotientTotal (U : Large Bits) (g : Nat→Routine) : Prop :=
  ∃ (A : CodeQuot U g) (d : NatQuot U g),QLegal A ∧ QPos d ∧
    ∀ F : RawQuot U g,∃ (t : NatQuot U g) (z w : RawQuot U g),
      (QVerdict A d F t z w true ∧ ∃ a,QVerify F a) ∨
      (QVerdict A d F t z w false ∧ ¬∃ a,QVerify F a)

theorem quotient_total_of_hull (U : Large Bits) (g : Nat→Routine) (h:HullTotal U g) :
    QuotientTotal U g := by
  obtain ⟨A,d,hA,hd,hl,hp,h⟩:=h
  let a : CodeRep U g:=⟨A,hA⟩
  let e : NatRep U g:=⟨d,hd⟩
  refine ⟨qCode a,qNat e,(legal_exact a).mpr hl,(pos_exact e).mpr hp,?_⟩
  intro F
  induction F using Quotient.inductionOn with
  | _ F =>
    obtain ⟨t,z,w,b,ht,hz,hw,hv,hb⟩:=h F.1 F.2
    let s : NatRep U g:=⟨t,ht⟩
    let v : RawRep U g:=⟨z,hz⟩
    let c : RawRep U g:=⟨w,hw⟩
    refine ⟨qNat s,qRaw v,qRaw c,?_⟩
    have hh:= (verdict_exact a e F s v c b).mpr hv
    have hs : b=true ↔ QSat (qRaw F):=hb
    cases b
    · right
      refine ⟨hh,?_⟩
      intro h
      have := hs.mpr ((sat_exists (qRaw F)).mpr h)
      contradiction
    · left
      exact ⟨hh,(sat_exists (qRaw F)).mp (hs.mp rfl)⟩

theorem quotient_source_total (P : Problem) (cl : CanonicalClosure P) : QuotientTotal P.U P.g :=
  quotient_total_of_hull _ _ (saturated_total P cl)

#print axioms raw_class_exact
#print axioms nat_class_exact
#print axioms code_class_exact
#print axioms verify_exact
#print axioms sat_exists
#print axioms legal_exact
#print axioms pos_exact
#print axioms verdict_exact
#print axioms quotient_total_of_hull
#print axioms quotient_source_total
end ATG.PaperII.SourceQuotient
