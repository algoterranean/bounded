import PaperIISourceBoundedLCC
/-! Exact coordinate model closure with represented canonical witnesses.
The representatives are the U-saturation of the listed actual source words.
This is not yet a proof that every ordinary FP operation is compiled into
the native routine class, nor a first-order bounded arithmetic model.
The required representational closure is isolated as concrete operations,
not assumed terminal totality. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.SaturatedSourceHull
open PaperI.Native ATG.PaperII ATG.PaperII.Loader
open ATG.PaperII.SourceModel ATG.PaperII.SourceStageAdequacy
open ATG.PaperII.SourcePrefixBudget ATG.PaperII.DynamicStages ATG.PaperII.DynamicLCC
open ATG.PaperII.FiniteFairIndices ATG.PaperII.SourceLCC
open ATG.PaperII.SourceCodeBudget ATG.PaperII.CanonicalRecords ATG.PaperII.CanonicalBounded
open ATG.PaperII.SourceBoundedLCC
abbrev Bits := PaperI.Native.Bits
abbrev Pair := Nat×Nat

def EqU {α : Type} (U : Large Bits) (f g : Bits→α) : Prop := U.mem (fun x=>f x=g x)

theorem equ_refl {α : Type} (U : Large Bits) (f : Bits→α) : EqU U f f :=
  U.mono (fun _ _=>rfl) U.whole

theorem equ_symm {α : Type} (U : Large Bits) {f g : Bits→α} (h:EqU U f g) : EqU U g f :=
  U.mono (fun _ he=>he.symm) h

theorem equ_trans {α : Type} (U : Large Bits) {f g h : Bits→α}
    (h1:EqU U f g) (h2:EqU U g h) : EqU U f h :=
  U.mono (fun _ he=>he.1.trans he.2) (U.inter h1 h2)

def Represented (U : Large Bits) (g : Nat→Routine) (f : Bits→Bits) : Prop :=
  ∃ j,EqU U f (value (g j))

def RepresentedNat (U : Large Bits) (g : Nat→Routine) (f : Bits→Nat) : Prop :=
  Represented U g (fun x=>List.replicate (f x) true)

theorem rep_source (U : Large Bits) (g : Nat→Routine) (j : Nat) :
    Represented U g (value (g j)) := ⟨j,equ_refl U _⟩

theorem rep_saturate (U : Large Bits) (g : Nat→Routine) {f f' : Bits→Bits}
    (hf:Represented U g f) (he:EqU U f' f) : Represented U g f' := by
  obtain ⟨j,hj⟩:=hf
  exact ⟨j,equ_trans U he hj⟩

theorem repNat_saturate (U : Large Bits) (g : Nat→Routine) {f f' : Bits→Nat}
    (hf:RepresentedNat U g f) (he:EqU U f' f) : RepresentedNat U g f' := by
  apply rep_saturate U g hf
  apply U.mono _ he
  intro x hx
  change List.replicate (f' x) true=List.replicate (f x) true
  rw [hx]

/-- Internal SAT quantifies only represented actual word routines. -/
def HullSAT (U : Large Bits) (g : Nat→Routine) (F : Bits→Bits) : Prop :=
  ∃ a : Bits→Bits,Represented U g a ∧ U.mem (fun x=>rawV (F x) (a x)=true)

theorem sats_same (U : Large Bits) (g : Nat→Routine) {F F' : Bits→Bits}
    (he:EqU U F F') : HullSAT U g F ↔ HullSAT U g F' := by
  constructor <;> rintro ⟨a,ha,hv⟩
  · refine ⟨a,ha,?_⟩
    apply U.mono _ (U.inter he hv)
    intro x hx
    rw [←hx.1]
    exact hx.2
  · refine ⟨a,ha,?_⟩
    apply U.mono _ (U.inter he hv)
    intro x hx
    rw [hx.1]
    exact hx.2

theorem sats_source (U : Large Bits) (g h : Nat→Routine)
    (hh:∀ j,Represented U g (value (h j)))
    (hg:∀ j,Represented U h (value (g j))) (i : Nat) :
    HullSAT U g (value (g i)) ↔ Positive U (fun j x=>value (g j) x) (fun j x=>value (h j) x) rawV i := by
  constructor
  · rintro ⟨a,⟨j,hj⟩,ha⟩
    obtain ⟨k,hk⟩:=hg j
    have he:=equ_trans U hj hk
    refine ⟨k,?_⟩
    apply U.mono _ (U.inter he ha)
    intro x hx
    change rawV (value (g i) x) (value (h k) x)=true
    rw [←hx.1]
    exact hx.2
  · rintro ⟨j,hj⟩
    exact ⟨value (h j),hh j,hj⟩

/-- Actual coordinate predicate, retaining an actual native packed word and
ordinary packed clock. The row predicate is the genuine first-terminal
chronology; eventual truth cannot be established by a fabricated record. -/
def NativeVerdict (A : Code) (d : Nat) (F : Bits) (t : Nat) (z w : Bits) (b : Bool) : Prop :=
  (∃ W : Nat→Nat,Term A F d t (records A F t) W) ∧
  checkPackedTrace .decision (markedCode .decision A) (mark F) t z=true ∧
  checkPackedClock (F.length+2) t d w=true ∧
  ((records A F t).getD t (initial .decision (some A) t)).state=(if b then A.q else A.q+1)

/-- Coordinate form of the literal totality assertion on the U-saturated
represented functions. All data are actual marked-code strings (encoded
by the native serializer), raw words (marker is affixed in checker),
unary numbers, and packed records. -/
def HullTotal (U : Large Bits) (g : Nat→Routine) : Prop :=
  ∃ (A : Bits→Code) (d : Bits→Nat),
    Represented U g (fun x=>markedCode .decision (A x)) ∧ RepresentedNat U g d ∧
    U.mem (fun x=>Legal .decision (A x)) ∧ U.mem (fun x=>0<d x) ∧
    ∀ F : Bits→Bits,Represented U g F →
      ∃ (t : Bits→Nat) (z w : Bits→Bits) (b : Bool),
      RepresentedNat U g t ∧ Represented U g z ∧ Represented U g w ∧
      U.mem (fun x=>NativeVerdict (A x) (d x) (F x) (t x) (z x) (w x) b) ∧
      (b=true↔HullSAT U g F)

/-- Specific source hypotheses, not a hypothesis about totality. -/
structure Problem where
  U : Large Bits
  g : Nat→Routine
  h : Nat→Routine
  R : Pair→NegativeFamily
  neg : Bits→Bits→Bits→Bool
  pairs : Bits→List Pair
  default : Bool
  compatible : LCC U (fun j x=>value (g j) x) (fun j x=>value (h j) x) rawV neg
  unbounded : ∀ K,U.mem (fun x=>K≤x.length)
  fair : ∀ k,U.mem (fun x=>∃ tail,pairs x=squarePrefix k++tail)
  negSem : ∀ i x p T,value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true →
      (checkOK ((R p).negativeCode x) ((R p).report x (value (g i) x) T) ↔
        neg x (value (g i) x) (value (h p.2) x)=true)
  negReady : ∀ i x p,p∈pairs x → let T:=elected g h R (pairs x) x (value (g i) x)
      value (g p.1) x=value (g i) x → rawV (value (g i) x) (value (h p.2) x)≠true →
        ((R p).report x (value (g i) x) T).ticks≤T →
          checkReady ((R p).negativeCode x) (value (g i) x) T ((R p).report x (value (g i) x) T)
  negTime : ∀ i p x T,((R p).report x (value (g i) x) T).ticks≤
      (R p).coeff*(x.length+2)^(R p).degree

def code (P : Problem) (x : Bits) := sourceCode P.g P.h P.R (P.pairs x) x P.default
def degree (x : Bits) := x.length+2
def budget (C D : Nat) (x : Bits) := C*(x.length+2)^D
def timeName (P : Problem) (i C D : Nat) (x : Bits) :=
  boundedTime (code P x) (value (P.g i) x) (budget C D x)
def traceName (P : Problem) (i C D : Nat) (x : Bits) :=
  traceAt (code P x) (value (P.g i) x) (budget C D x)
def clockName (P : Problem) (i C D : Nat) (x : Bits) :=
  clockAt (code P x) (value (P.g i) x) (budget C D x) (degree x)

theorem canonical_source (P : Problem) (i : Nat) :
    ∃ C D b,
      (b=true↔Positive P.U (fun j x=>value (P.g j) x) (fun j x=>value (P.h j) x) rawV i) ∧
      P.U.mem (fun x=>NativeVerdict (code P x) (degree x) (value (P.g i) x)
        (timeName P i C D x) (traceName P i C D x) (clockName P i C D x) b) := by
  obtain ⟨C,D,b,hb,hh⟩:=bounded_source_lcc P.U P.g P.h P.R P.neg i P.pairs P.default P.compatible
    P.unbounded P.fair (P.negSem i) (P.negReady i) (P.negTime i)
  refine ⟨C,D,b,hb,?_⟩
  apply P.U.mono _ hh
  intro x hx
  obtain ⟨hB,Z,z,w,W,hTerm,hz,hw,hv⟩:=hx
  exact canonical_event (code P x) (value (P.g i) x) (budget C D x) (degree x) _ b Z W
    (source_code_legal _ _ _ _ _ _) hTerm hB hv

/-- A concrete closure interface for actual native source representatives.
No success verdict occurs in any assumption, and fixed bounds C,D may be
chosen independently of any terminal. Inclusion of each explicit bounded
constructor in the ordinary FP hull is the next resource/class compiler
obligation, not a consequence of polynomial output lengths alone. -/
structure CanonicalClosure (P : Problem) : Prop where
  h_to_g : ∀ j,Represented P.U P.g (value (P.h j))
  g_to_h : ∀ j,Represented P.U P.h (value (P.g j))
  representedCode : Represented P.U P.g (fun x=>markedCode .decision (code P x))
  representedDegree : RepresentedNat P.U P.g degree
  representedTime : ∀ i C D,RepresentedNat P.U P.g (timeName P i C D)
  representedTrace : ∀ i C D,Represented P.U P.g (traceName P i C D)
  representedClock : ∀ i C D,Represented P.U P.g (clockName P i C D)

/-- The coordinate proof supplies one common actual code and one common
ordinary degree for every represented input. Witnesses are the fixed
bounded canonical names, never the full-list unbounded elapsed tally.
Every U-equivalent input obtains the same result. -/
theorem saturated_total (P : Problem) (cl : CanonicalClosure P) : HullTotal P.U P.g := by
  refine ⟨code P,degree,cl.representedCode,cl.representedDegree,P.U.mono (fun x _=>source_code_legal _ _ _ _ _ _) P.U.whole,
    P.U.mono (fun x _=>by unfold degree; omega) P.U.whole,?_⟩
  intro F hF
  obtain ⟨i,hi⟩:=hF
  obtain ⟨C,D,b,hb,hh⟩:=canonical_source P i
  refine ⟨timeName P i C D,traceName P i C D,clockName P i C D,b,cl.representedTime _ _ _,
    cl.representedTrace _ _ _,cl.representedClock _ _ _,?_,?_⟩
  · apply P.U.mono _ (P.U.inter hi hh)
    intro x hx
    rw [hx.1]
    exact hx.2
  · exact hb.trans ((sats_source P.U P.g P.h cl.h_to_g cl.g_to_h i).symm.trans (sats_same P.U P.g hi).symm)

#print axioms equ_refl
#print axioms equ_symm
#print axioms equ_trans
#print axioms rep_source
#print axioms rep_saturate
#print axioms repNat_saturate
#print axioms sats_same
#print axioms sats_source
#print axioms canonical_source
#print axioms saturated_total
end ATG.PaperII.SaturatedSourceHull
