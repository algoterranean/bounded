import PaperIIBoundedSearchTransfer
/-! Arbitrary fixed nested bounded-number matrices. Every bounded
existential is truly searched over its supplied finite unary range.
The exact computational interface is inclusion of the corresponding
finite search operations in the named closed function language. -/
namespace ATG.PaperII.RecursiveBoundedMatrix
open PaperI.Native ATG.PaperII ATG.PaperII.SourceModel
open ATG.PaperII.SaturatedSourceHull ATG.PaperII.FirstOrderHull ATG.PaperII.BoundedSearchTransfer
abbrev Bits := PaperI.Native.Bits

inductive Matrix : Nat→Type
  | atom {k : Nat} (test : (Fin k→Val)→Bool) : Matrix k
  | neg {k : Nat} (p : Matrix k) : Matrix k
  | conj {k : Nat} (p q : Matrix k) : Matrix k
  | ex {k : Nat} (bound : (Fin k→Val)→Nat) (body : Matrix (k+1)) : Matrix k

def extendVal {k : Nat} (a : Fin k→Val) (n : Nat) : Fin (k+1)→Val :=
  Fin.snoc (α:=fun _=>Val) a (Sum.inl n)
def extendRep {k : Nat} (r : Fin k→Bits→Val) (n : Bits→Nat) : Fin (k+1)→Bits→Val :=
  Fin.snoc (α:=fun _=>Bits→Val) r (fun x=>Sum.inl (n x))

theorem extend_coordinate {k : Nat} (r : Fin k→Bits→Val) (n : Bits→Nat) (x : Bits) :
    (fun j=>extendRep r n j x)=extendVal (fun j=>r j x) (n x) := by
  funext j
  refine Fin.lastCases ?_ (fun i=>?_) j
  · simp [extendRep,extendVal]
  · simp [extendRep,extendVal]

theorem extend_represented {k : Nat} (U : Large Bits) (g : Nat→Routine) (r : Fin k→Bits→Val)
    (hr:∀ j,RepVal U g (r j)) (n : Bits→Nat) (hn:RepresentedNat U g n) :
    ∀ j,RepVal U g (extendRep r n j) := by
  intro j
  refine Fin.lastCases ?_ (fun i=>?_) j
  · simpa [extendRep] using repval_nat U g n hn
  · simpa [extendRep] using hr i

def eval : {k : Nat}→Matrix k→(Fin k→Val)→Bool
  | _,.atom p,a => p a
  | _,.neg p,a => !(eval p a)
  | _,.conj p q,a => eval p a && eval q a
  | _,.ex bound p,a => (List.range (bound a+1)).any (fun n=>eval p (extendVal a n))

def named (S : Signature) : {k : Nat}→Matrix k→Prop
  | _,.atom _=>True
  | _,.neg p=>named S p
  | _,.conj p q=>named S p ∧ named S q
  | _,.ex bound p=>named S p ∧ SearchNamed S bound (fun a n=>eval p (extendVal a n))

def holds (U : Large Bits) (g : Nat→Routine) : {k : Nat}→Matrix k→(Fin k→Bits→Val)→Prop
  | _,.atom p,r=>U.mem (fun x=>p (fun j=>r j x)=true)
  | _,.neg p,r=>¬holds U g p r
  | _,.conj p q,r=>holds U g p r ∧ holds U g q r
  | _,.ex bound p,r=>∃ n : Bits→Nat,RepresentedNat U g n ∧
      U.mem (fun x=>n x≤bound (fun j=>r j x)) ∧ holds U g p (extendRep r n)

theorem eval_ex {k : Nat} (b : (Fin k→Val)→Nat) (p : Matrix (k+1)) (a : Fin k→Val) :
    eval (.ex b p) a=true ↔ ∃ n≤b a,eval p (extendVal a n)=true := by
  simp only [eval,List.any_eq_true,List.mem_range]
  constructor <;> rintro ⟨n,hn,hp⟩ <;> exact ⟨n,by omega,hp⟩

/-- Full induction on the fixed bounded matrix: represented bounded
numeric quantification is absolute; no string quantifier is collapsed. -/
theorem bounded_matrix_absolute (S : Signature) (U : Large Bits) (g : Nat→Routine)
    (cl : OpClosed S U g) {k : Nat} (p : Matrix k) (hp:named S p)
    (r : Fin k→Bits→Val) (hr:∀ j,RepVal U g (r j)) :
    holds U g p r ↔ U.mem (fun x=>eval p (fun j=>r j x)=true) := by
  induction p with
  | atom p => rfl
  | neg p ih =>
    have hi:=ih hp r hr
    change (¬holds U g p r) ↔ U.mem (fun x=>(!(eval p (fun j=>r j x)))=true)
    rw [hi,←complement_iff]
    constructor <;> intro h <;> apply U.mono _ h <;> intro x hx <;> cases he:eval p (fun j=>r j x) <;> simp_all
  | conj p q ihp ihq =>
    have hi:=ihp hp.1 r hr
    have hj:=ihq hp.2 r hr
    change holds U g p r ∧ holds U g q r ↔ U.mem (fun x=>(eval p (fun j=>r j x) && eval q (fun j=>r j x))=true)
    rw [hi,hj]
    constructor
    · rintro ⟨h1,h2⟩
      exact U.mono (fun _ h=>Bool.and_eq_true_iff.mpr h) (U.inter h1 h2)
    · intro h
      exact ⟨U.mono (fun _ hh=>(Bool.and_eq_true_iff.mp hh).1) h,U.mono (fun _ hh=>(Bool.and_eq_true_iff.mp hh).2) h⟩
  | ex bound body ih =>
    have hh:=bounded_exists S U g cl bound (fun a n=>eval body (extendVal a n)) hp.2 r hr
    change (∃ n,RepresentedNat U g n ∧ U.mem (fun x=>n x≤bound (fun j=>r j x)) ∧ holds U g body (extendRep r n)) ↔ _
    constructor
    · rintro ⟨n,hn,hb,he⟩
      have htest:U.mem (fun x=>eval body (fun j=>extendRep r n j x)=true):=
        (ih hp.1 (extendRep r n) (extend_represented U g r hr n hn)).mp he
      have ht:U.mem (fun x=>n x≤bound (fun j=>r j x) ∧ eval body (extendVal (fun j=>r j x) (n x))=true):=by
        apply U.mono _ (U.inter hb htest)
        intro x hx
        rw [←extend_coordinate]
        exact hx
      exact U.mono (fun x hx=>(eval_ex bound body _).mpr hx) (hh.mpr ⟨n,hn,ht⟩)
    · intro he
      have he':U.mem (fun x=>∃ n≤bound (fun j=>r j x),eval body (extendVal (fun j=>r j x) n)=true):=
        U.mono (fun x hx=>(eval_ex bound body _).mp hx) he
      obtain ⟨n,hn,hh⟩:=hh.mp he'
      refine ⟨n,hn,U.mono (fun _ hx=>hx.1) hh,?_⟩
      apply (ih hp.1 (extendRep r n) (extend_represented U g r hr n hn)).mpr
      apply U.mono _ hh
      intro x hx
      rw [extend_coordinate]
      exact hx.2

#print axioms extend_coordinate
#print axioms extend_represented
#print axioms eval_ex
#print axioms bounded_matrix_absolute
end ATG.PaperII.RecursiveBoundedMatrix
