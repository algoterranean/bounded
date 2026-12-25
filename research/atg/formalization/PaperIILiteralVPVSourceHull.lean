import PaperIIRecursiveBoundedMatrix
import GrammarVPVTextbookTheory
/-! The exact existing Cook--Nguyen intrinsic formation syntax and
literal textbook axiom family on the actual source hull, with canonical
finite-set strings and unary numbers. Closure for formed operations
is explicit; arbitrary polynomial-output operations are NOT asserted
to be source-computable. -/
set_option maxRecDepth 10000
namespace ATG.PaperII.LiteralVPVSourceHull
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.SourceQuotient
open ATG.GrammarVPVSorted ATG.GrammarVPVFormation ATG.GrammarVPVProofSemantics
open ATG.GrammarVPVLiteralBase ATG.GrammarVPVTextbookTheory ATG.GrammarVPVUniversalSourceLK
open ATG.GrammarVPVBase ATG.GrammarVPVLanguage ATG.GrammarVPVNamed
open ATG.CanonicalStrings
noncomputable section
open Classical
abbrev Bits := PaperI.Native.Bits

def TypedRep (U : Large Bits) (g : Nat→Routine) : (s : Ty)→(Bits→Car s)→Prop
  | .num,f => RepresentedNat U g f
  | .str,f => Represented U g (fun x=>(f x).val)

theorem typed_saturate (U : Large Bits) (g : Nat→Routine) {s : Ty}
    {f h : Bits→Car s} (hf:TypedRep U g s f) (he:EqU U h f) :
    TypedRep U g s h := by
  cases s
  · exact repNat_saturate U g hf he
  · apply rep_saturate U g hf
    exact U.mono (fun _ hx=>congrArg Subtype.val hx) he

abbrev TRep (U : Large Bits) (g : Nat→Routine) (s : Ty) := {f : Bits→Car s // TypedRep U g s f}
abbrev TCar (U : Large Bits) (g : Nat→Routine) (s : Ty) :=
  Quotient (RepSetoid U (TypedRep U g s))

def qrep {U : Large Bits} {g : Nat→Routine} {s : Ty} (f : Bits→Car s)
    (hf:TypedRep U g s f) : TCar U g s := Quotient.mk _ ⟨f,hf⟩

theorem qrep_eq {U : Large Bits} {g : Nat→Routine} {s : Ty} (f h : Bits→Car s)
    (hf:TypedRep U g s f) (hh:TypedRep U g s h) :
    qrep f hf=qrep h hh ↔ EqU U f h :=
  ⟨fun he=>Quotient.exact he,fun he=>Quotient.sound he⟩

def chooseRep {U : Large Bits} {g : Nat→Routine} {s : Ty} (x : TCar U g s) : TRep U g s :=
  Classical.choose (Quotient.exists_rep x)

theorem chooseRep_eq {U : Large Bits} {g : Nat→Routine} {s : Ty} (x : TCar U g s) :
    qrep (chooseRep x).1 (chooseRep x).2=x :=
  Classical.choose_spec (Quotient.exists_rep x)

def ClosedOp (U : Large Bits) (g : Nat→Routine) {k : Nat} {arg : Fin k→Ty} {s : Ty}
    (f : Op k arg s) : Prop :=
  ∀ (r : (j : Fin k)→Bits→Car (arg j)),(∀ j,TypedRep U g (arg j) (r j)) →
    TypedRep U g s (fun x=>f.run (fun j=>r j x))

/-- Exact closure for actual CN intrinsic code constructors; the
ordinary source representation theorem is not assumed discharged.
The empty raw word represents both numeric zero's unary encoding
and the empty canonical finite-set string. -/
structure CNClosed (U : Large Bits) (g : Nat→Routine) : Prop where
  emptyName : Represented U g (fun _=>[])
  formed : ∀ {k arg s} (f : Code k arg s),ClosedOp U g (realizeCode f)
  le : ClosedOp U g leOp
  bit : ClosedOp U g bitOp

def defaultCar (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) : (s : Ty)→TCar U g s
  | .num => qrep (fun _=>0) cl.emptyName
  | .str => qrep (fun _=>⟨[],Or.inl rfl⟩) cl.emptyName

def qapply (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    {k : Nat} {arg : Fin k→Ty} {s : Ty} (f : Op k arg s)
    (x : (j : Fin k)→TCar U g (arg j)) : TCar U g s :=
  if h : ClosedOp U g f then
    qrep (fun a=>f.run (fun j=>(chooseRep (x j)).1 a)) (h _ (fun j=>(chooseRep (x j)).2))
  else defaultCar U g cl s

theorem qapply_closed (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    {k : Nat} {arg : Fin k→Ty} {s : Ty} (f : Op k arg s) (hf:ClosedOp U g f)
    (r : (j : Fin k)→Bits→Car (arg j)) (hr:∀ j,TypedRep U g (arg j) (r j)) :
    qapply U g cl f (fun j=>qrep (r j) (hr j))=qrep (fun a=>f.run (fun j=>r j a)) (hf r hr) := by
  unfold qapply
  rw [dif_pos hf]
  apply (qrep_eq _ _ _ _).mpr
  have he (j : Fin k):EqU U (chooseRep (qrep (r j) (hr j))).1 (r j):=
    (qrep_eq _ _ _ _).mp (chooseRep_eq (qrep (r j) (hr j)))
  have hall:=U.all_list (List.finRange k) (fun j a=>(chooseRep (qrep (r j) (hr j))).1 a=r j a)
    (fun j _=>he j)
  apply U.mono _ hall
  intro a ha
  exact congrArg f.run (funext (fun j=>ha j (List.mem_finRange j)))

/-- This is the generic Interp of the existing exact printed LK2 soundness
proof. Its operations outside the literal formed language may be given
arbitrary defaults; no such nonclosed op is used in a literal axiom. -/
def model (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) : Interp :=
  ⟨TCar U g,fun f x=>qapply U g cl f x⟩

def ClosedTerm (U : Large Bits) (g : Nat→Routine) {k : Nat} {ctx : Fin k→Ty} :
    {s : Ty}→Term ctx s→Prop
  | _,.var _=>True
  | _,.app f ts=>ClosedOp U g f ∧ ∀ j,ClosedTerm U g (ts j)

def ClosedMatrix (U : Large Bits) (g : Nat→Routine) {k : Nat} {ctx : Fin k→Ty} :
    Matrix ctx→Prop
  | .falsum=>True
  | .equal a b=>ClosedTerm U g a ∧ ClosedTerm U g b
  | .impl p q=>ClosedMatrix U g p ∧ ClosedMatrix U g q

theorem formed_term_closed (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) :
    {k : Nat} → {ctx : Fin k→Ty} → {s : Ty} → (t : CTerm k ctx s) →
    ClosedTerm U g (realizeTerm t)
  | _,_,_,@CTerm.var k ctx j=>trivial
  | _,_,_,@CTerm.app k _ ctx _ s f ts=>⟨cl.formed f,fun j=>formed_term_closed U g cl (ts j)⟩

theorem one_closed (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    {k : Nat} {ctx : Fin k→Ty} : ClosedTerm U g (oneT (ctx:=ctx)) := by
  exact ⟨cl.formed Code.one,fun j=>Fin.elim0 j⟩

theorem formed_matrix_closed (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) :
    {k : Nat} → {ctx : Fin k→Ty} → (p : CMatrix k ctx) →
    ClosedMatrix U g (realizeMatrix p)
  | _,_,.falsum=>trivial
  | _,_,.equal a b=>⟨formed_term_closed U g cl a,formed_term_closed U g cl b⟩
  | _,_,.le a b=>by
    refine ⟨⟨cl.le,?_⟩,one_closed U g cl⟩
    intro j
    fin_cases j
    · exact formed_term_closed U g cl a
    · exact formed_term_closed U g cl b
  | _,_,.bit a b=>by
    refine ⟨⟨cl.bit,?_⟩,one_closed U g cl⟩
    intro j
    refine Fin.cases ?_ (fun i=>?_) j
    · exact formed_term_closed U g cl a
    · exact formed_term_closed U g cl b
  | _,_,.impl p q=>⟨formed_matrix_closed U g cl p,formed_matrix_closed U g cl q⟩

theorem term_rep (U : Large Bits) (g : Nat→Routine) {k : Nat} {ctx : Fin k→Ty} {s : Ty}
    (t : Term ctx s) (ht:ClosedTerm U g t)
    (r : (j : Fin k)→Bits→Car (ctx j)) (hr:∀ j,TypedRep U g (ctx j) (r j)) :
    TypedRep U g s (fun a=>eval (fun j=>r j a) t) := by
  induction t with
  | var j=>exact hr j
  | app f ts ih=>exact ht.1 _ (fun j=>ih j (ht.2 j))

theorem term_coord (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    {k : Nat} {ctx : Fin k→Ty} {s : Ty} (t : Term ctx s) (ht:ClosedTerm U g t)
    (r : (j : Fin k)→Bits→Car (ctx j)) (hr:∀ j,TypedRep U g (ctx j) (r j)) :
    ev (model U g cl) (fun j=>qrep (r j) (hr j)) t=
      qrep (fun a=>eval (fun j=>r j a) t) (term_rep U g t ht r hr) := by
  induction t with
  | var j=>rfl
  | app f ts ih=>
    change qapply U g cl f (fun j=>ev (model U g cl) (fun j=>qrep (r j) (hr j)) (ts j))=_
    have he:=funext (fun j=>ih j (ht.2 j))
    rw [he]
    exact qapply_closed U g cl f ht.1 _ (fun j=>term_rep U g (ts j) (ht.2 j) r hr)

theorem large_imp (U : Large Bits) (p q : Bits→Prop) :
    (U.mem p→U.mem q) ↔ U.mem (fun x=>p x→q x) := by
  constructor
  · intro h
    have hall:U.mem (fun x=>p x∨¬p x):=U.mono (fun _ _=>Classical.em _) U.whole
    rcases U.split hall with hp|hn
    · exact U.mono (fun _ hx _=>hx) (h hp)
    · exact U.mono (fun _ hx hp=>False.elim (hx hp)) hn
  · intro hi hp
    exact U.mono (fun _ hx=>hx.1 hx.2) (U.inter hi hp)

theorem matrix_coord (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    {k : Nat} {ctx : Fin k→Ty} (p : Matrix ctx) (hp:ClosedMatrix U g p)
    (r : (j : Fin k)→Bits→Car (ctx j)) (hr:∀ j,TypedRep U g (ctx j) (r j)) :
    satM (model U g cl) (fun j=>qrep (r j) (hr j)) p ↔
      U.mem (fun a=>satisfies (fun j=>r j a) p) := by
  induction p with
  | falsum =>exact ⟨False.elim,U.proper⟩
  | equal a b=>
    change ev (model U g cl) _ a=ev (model U g cl) _ b ↔ _
    rw [term_coord U g cl a hp.1 r hr,term_coord U g cl b hp.2 r hr]
    exact qrep_eq _ _ _ _
  | impl a b ih1 ih2=>
    change (satM (model U g cl) _ a→satM (model U g cl) _ b) ↔ _
    rw [ih1 hp.1,ih2 hp.2]
    exact large_imp U _ _

theorem literal_models (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g) :
    Models (model U g cl) (Image LiteralVPV) := by
  rintro a ⟨b,hb,rfl⟩ x
  let r:=fun j=>(chooseRep (x j)).1
  have hr (j : Fin b.k):TypedRep U g (b.ctx j) (r j):=(chooseRep (x j)).2
  have he:x=(fun j=>qrep (r j) (hr j)):=funext (fun j=>(chooseRep_eq (x j)).symm)
  rw [he]
  apply (matrix_coord U g cl (realizeMatrix b.matrix) (formed_matrix_closed U g cl _) r hr).mpr
  exact U.mono (fun _ _=>literal_axiom_std b hb _) U.whole

/-- Existing exact printed CN LK2 syntactic soundness now applies to
every literal VPV theorem in this source-coordinate typed model. -/
theorem literal_proof_sound (U : Large Bits) (g : Nat→Routine) (cl : CNClosed U g)
    (p : ATG.GrammarVPVTextbookSyntax.CNFormula EmptyCtx)
    (h:ATG.GrammarVPVTextbookLK2.Provable LiteralVPV p) :
    ATG.GrammarVPVTextbookSyntax.cnSat (model U g cl) (fun j=>Fin.elim0 j) p :=
  ATG.GrammarVPVTextbookLK2.theorem_sound _ (literal_models U g cl) h

#print axioms typed_saturate
#print axioms qrep_eq
#print axioms chooseRep_eq
#print axioms qapply_closed
#print axioms formed_term_closed
#print axioms one_closed
#print axioms formed_matrix_closed
#print axioms term_rep
#print axioms term_coord
#print axioms large_imp
#print axioms matrix_coord
#print axioms literal_models
#print axioms literal_proof_sound
end
end ATG.PaperII.LiteralVPVSourceHull
