import BooleanDerivative

namespace ATG.DerivativeRank
open ATG.BooleanDerivative

variable {A : Type} [DecidableEq A]

abbrev Func (A : Type) := List A→Bool

def zeroF : Func A := fun _ => false

def xorF (f g : Func A) : Func A := fun z => f z ^^ g z

def scaled (b : Bool) (f : Func A) : Func A := if b then f else zeroF

/-- Explicit XOR linear combination of a supplied list of functions. -/
def combine : List (Func A)→List Bool→Func A
  | f::fs,b::bs => xorF (scaled b f) (combine fs bs)
  | _,_ => zeroF

def allZero (bs : List Bool) : Prop := ∀ b, b∈bs→b=false

def independent (fs : List (Func A)) : Prop :=
  ∀ bs, bs.length=fs.length →
    (∀ z, z.Nodup → combine fs bs z=false) → allZero bs

def lowZero (r : Nat) (fs : List (Func A)) : Prop :=
  ∀ f, f∈fs → ∀ z, z.length≤r → f z=false

theorem combine_allzero (fs : List (Func A)) (bs : List Bool)
    (hz : allZero bs) : combine fs bs=zeroF := by
  funext z
  induction fs generalizing bs with
  | nil => rfl
  | cons f fs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hb := hz b (by simp)
      have ht := ih bs (fun a ha => hz a (List.mem_cons_of_mem _ ha))
      simp [combine,hb,xorF,scaled,ht,zeroF]

theorem combine_point_zero (fs : List (Func A)) (bs : List Bool) (z : List A)
    (h : ∀ f, f∈fs → f z=false) : combine fs bs z=false := by
  induction fs generalizing bs with
  | nil => rfl
  | cons f fs ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      have hf := h f (by simp)
      have hr := ih bs (fun g hg => h g (List.mem_cons_of_mem f hg))
      cases b <;> simp [combine,scaled,xorF,zeroF,hf,hr]

/-- Actual triangular acquired verifier rows: each first point is
accepted by its own function and rejected by every later row. -/
def triangular : List (Func A)→List (List A)→Prop
  | f::fs,p::ps => p.Nodup ∧ f p=true ∧
      (∀ g, g∈fs → g p=false) ∧ triangular fs ps
  | [],[] => True
  | _,_ => False

/-- Vanishing of a combination on all acquired points forces every
coefficient to vanish, by successive triangular pivots. -/
theorem triangular_detect (fs : List (Func A)) (ps : List (List A))
    (tri : triangular fs ps) (bs : List Bool) (size : bs.length=fs.length)
    (zero : ∀ p, p∈ps → combine fs bs p=false) :
    allZero bs := by
  induction fs generalizing ps bs with
  | nil =>
    have hb : bs=[] := by simpa using size
    simp [hb,allZero]
  | cons f fs ih =>
    cases ps with
    | nil => simp [triangular] at tri
    | cons p ps =>
      cases bs with
      | nil => simp at size
      | cons b bs =>
        obtain ⟨_,hf,hzero,htri⟩ := tri
        have hval := zero p (by simp)
        have ht := combine_point_zero fs bs p hzero
        have hb : b=false := by
          cases h : b <;> simp [combine,xorF,scaled,zeroF,h,hf,ht] at hval ⊢
        have htail : ∀ p, p∈ps → combine fs bs p=false := by
          intro a ha
          have h := zero a (List.mem_cons_of_mem _ ha)
          simpa [combine,xorF,scaled,hb,zeroF] using h
        have hres := ih ps htri bs (by simpa using size) htail
        intro a ha
        rcases List.mem_cons.mp ha with he|he
        · exact he.trans hb
        · exact hres a he

theorem triangular_point_nodup (fs : List (Func A)) (ps : List (List A))
    (tri : triangular fs ps) : ∀ p, p∈ps→p.Nodup := by
  induction fs generalizing ps with
  | nil => cases ps <;> simp [triangular] at *
  | cons f fs ih =>
    cases ps with
    | nil => simp [triangular] at tri
    | cons p ps =>
      obtain ⟨hp,_,_,ht⟩ := tri
      intro x hx
      rcases List.mem_cons.mp hx with he|he
      · exact he.symm ▸ hp
      · exact ih ps ht x he

theorem triangular_independent (fs : List (Func A)) (ps : List (List A))
    (tri : triangular fs ps) : independent fs := by
  intro bs hb hz
  exact triangular_detect fs ps tri bs hb (fun p hp => hz p (triangular_point_nodup fs ps tri p hp))

structure Cube (A : Type) [DecidableEq A] (r : Nat) where
  dirs : List A
  base : List A
  order : dirs.length=r+1
  ndDirs : dirs.Nodup
  ndBase : base.Nodup
  apart : disjoint dirs base

def cubeValue {r : Nat} (c : Cube A r) (f : Func A) : Bool :=
  derivative f c.dirs c.base

theorem cube_zero {r : Nat} (c : Cube A r) : cubeValue c zeroF=false :=
  constant_zero_derivative _ _

theorem cube_add {r : Nat} (c : Cube A r) (f g : Func A) :
    cubeValue c (xorF f g)=(cubeValue c f ^^ cubeValue c g) :=
  derivative_linear _ _ _ _

theorem cube_scale {r : Nat} (c : Cube A r) (b : Bool) (f : Func A) :
    cubeValue c (scaled b f)=(if b then cubeValue c f else false) := by
  cases b <;> simp [scaled,cube_zero]

/-- Remove a first derivative pivot from every remaining row. -/
def reduce {r : Nat} (pivot : Func A) (c : Cube A r) (f : Func A) : Func A :=
  xorF f (scaled (cubeValue c f) pivot)

/-- Exact row-elimination identity: any combination of reduced rows
equals the original combination plus its measured pivot coefficient. -/
theorem reduce_combine {r : Nat} (pivot : Func A) (c : Cube A r)
    (fs : List (Func A)) (bs : List Bool) :
    combine (fs.map (reduce pivot c)) bs =
      xorF (combine fs bs) (scaled (cubeValue c (combine fs bs)) pivot) := by
  funext z
  induction fs generalizing bs with
  | nil => simp [combine,cube_zero,scaled,xorF,zeroF]
  | cons f fs ih =>
    cases bs with
    | nil => simp [combine,cube_zero,scaled,xorF,zeroF]
    | cons b bs =>
      have ht := ih bs
      simp only [List.map_cons,combine,reduce,cube_add,cube_scale,xorF] at *
      -- The remaining identity is the finite Boolean row operation.
      cases hb : b <;> cases hf : cubeValue c f <;>
        cases hg : cubeValue c (combine fs bs) <;>
        cases hp : pivot z <;> cases hfv : f z <;>
        cases hgv : combine fs bs z <;>
        simp [scaled,zeroF,xorF,hb,hf,hg,hp,hfv,hgv,ht]

/-- Reduction preserves low-pool zero on every row. -/
theorem reduce_low {r : Nat} (pivot : Func A) (c : Cube A r)
    (fs : List (Func A)) (low : lowZero r (pivot::fs)) :
    lowZero r (fs.map (reduce pivot c)) := by
  intro g hg z hz
  obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hg
  have hp := low pivot (by simp) z hz
  have h0 := low f (List.mem_cons_of_mem _ hf) z hz
  cases h : cubeValue c f <;> simp [reduce,xorF,scaled,zeroF,h,hp,h0]

/-- Reduction preserves independence of the remaining rows because
a vanishing reduced combination would give a vanishing original
combination with its explicitly determined first coefficient. -/
theorem reduce_independent {r : Nat} (pivot : Func A) (c : Cube A r)
    (fs : List (Func A)) (ind : independent (pivot::fs)) :
    independent (fs.map (reduce pivot c)) := by
  intro bs hb hz
  let u := cubeValue c (combine fs bs)
  have hsize : (u::bs).length=(pivot::fs).length := by simpa using hb
  have hzero : ∀ z, z.Nodup → combine (pivot::fs) (u::bs) z=false := by
    intro z hn
    have he := congrFun (reduce_combine pivot c fs bs) z
    have h := hz z hn
    rw [he] at h
    change (scaled u pivot z ^^ combine fs bs z)=false
    change (combine fs bs z ^^ scaled u pivot z)=false at h
    simpa only [Bool.xor_comm] using h
  have h := ind (u::bs) hsize hzero
  exact fun b hb => h b (List.mem_cons_of_mem u hb)

/-- Any first row of an independent family has a nonzero evaluation
on a distinct support; this is obtained without assuming a degree. -/
theorem pivot_nonzero (f : Func A) (fs : List (Func A))
    (ind : independent (f::fs)) : ∃ z, z.Nodup ∧ f z=true := by
  by_cases h : ∃ z, z.Nodup ∧ f z=true
  · exact h
  · have hz : ∀ z, z.Nodup → f z=false := by
      intro z hn
      cases he : f z
      · rfl
      · exact False.elim (h ⟨z,hn,he⟩)
    let bs := List.replicate fs.length false
    have hbs : allZero bs := by intro b hb; simp [bs] at hb; exact hb.2
    have hn : (true::bs).length=(f::fs).length := by simp [bs]
    have hp : ∀ z, z.Nodup → combine (f::fs) (true::bs) z=false := by
      intro z hnd
      simp [combine,scaled,xorF,combine_allzero fs bs hbs,zeroF,hz z hnd]
    have hfalse := ind (true::bs) hn hp true (by simp)
    contradiction

/-- A chosen derivative column is a true pivot for the first row. -/
theorem pivot_cube (r : Nat) (f : Func A) (fs : List (Func A))
    (low : lowZero r (f::fs)) (ind : independent (f::fs)) :
    ∃ c : Cube A r, cubeValue c f=true := by
  obtain ⟨y,nd,one⟩ := pivot_nonzero f fs ind
  obtain ⟨I,z,horder,hI,hz,hdj,hw⟩ :=
    high_derivative_exists f r (low f (by simp)) y nd one
  exact ⟨⟨I,z,horder,hI,hz,hdj⟩,hw⟩

/-- A finite cube list separates all nonzero coefficient combinations. -/
def separates {r : Nat} (fs : List (Func A)) (cs : List (Cube A r)) : Prop :=
  ∀ bs, bs.length=fs.length →
    (∀ c, c∈cs → cubeValue c (combine fs bs)=false) → allZero bs

/-- Construct exactly one derivative column per independent row by
Boolean row elimination. This proves the full square derivative
matrix has trivial left kernel, not merely separate per-row witnesses. -/
theorem derivative_basis (r : Nat) (fs : List (Func A))
    (low : lowZero r fs) (ind : independent fs) :
    ∃ cs : List (Cube A r), cs.length=fs.length ∧ separates fs cs := by
  -- Use induction on the row count since reduction changes the rows.
  generalize hlen : fs.length=n
  induction n generalizing fs with
  | zero =>
    have hf : fs=[] := by simpa using hlen
    subst fs
    refine ⟨[],rfl,?_⟩
    intro bs hb _
    have h : bs=[] := by simpa using hb
    simp [h,allZero]
  | succ n ih =>
    cases fs with
    | nil => simp at hlen
    | cons f fs =>
      obtain ⟨c,hpivot⟩ := pivot_cube r f fs low ind
      have hrlen : (fs.map (reduce f c)).length=n := by simpa using hlen
      obtain ⟨tail,hlenTail,hsep⟩ :=
        ih (fs.map (reduce f c)) (reduce_low f c fs low)
          (reduce_independent f c fs ind) hrlen
      refine ⟨c::tail,by simp [hlenTail],?_⟩
      intro bs hb hz
      cases bs with
      | nil => simp at hb
      | cons b bs =>
        let u := cubeValue c (combine fs bs)
        have hfirst := hz c (by simp)
        have hbu : b=u := by
          change cubeValue c (xorF (scaled b f) (combine fs bs))=false at hfirst
          rw [cube_add,cube_scale,hpivot] at hfirst
          cases h : b <;> cases hu : u <;>
            simp [u,h,hu] at hfirst ⊢
        have heq : combine (f::fs) (b::bs)=combine (fs.map (reduce f c)) bs := by
          rw [reduce_combine f c fs bs]
          funext z
          change (scaled b f z ^^ combine fs bs z) =
            (combine fs bs z ^^ scaled u f z)
          rw [hbu,Bool.xor_comm]
        have htail : ∀ k, k∈tail →
            cubeValue k (combine (fs.map (reduce f c)) bs)=false := by
          intro k hk
          rw [← heq]
          exact hz k (List.mem_cons_of_mem _ hk)
        have hzbs := hsep bs (by simpa using hb) htail
        have hzero := combine_allzero fs bs hzbs
        have hu : u=false := by simp [u,hzero,cube_zero]
        intro a ha
        rcases List.mem_cons.mp ha with he|he
        · exact he.trans (hbu.trans hu)
        · exact hzbs a he

/-- Direct G447 specialization: triangular evaluation data on actual
distinct support witnesses and low-pool zeros yield L cube columns
with trivial left kernel. -/
theorem triangular_derivative_basis (r : Nat) (fs : List (Func A))
    (ps : List (List A)) (tri : triangular fs ps) (low : lowZero r fs) :
    ∃ cs : List (Cube A r), cs.length=fs.length ∧ separates fs cs :=
  derivative_basis r fs low (triangular_independent fs ps tri)

/-- Explicit binary dot product with the matrix column's Boolean rows. -/
def dotBits : List Bool→List Bool→Bool
  | b::bs,a::as => (b && a) ^^ dotBits bs as
  | _,_ => false

theorem cube_matrix_combination {r : Nat} (c : Cube A r)
    (fs : List (Func A)) (bs : List Bool) :
    cubeValue c (combine fs bs)=dotBits bs (fs.map (cubeValue c)) := by
  induction fs generalizing bs with
  | nil => cases bs <;> exact cube_zero c
  | cons f fs ih =>
    cases bs with
    | nil => exact cube_zero c
    | cons b bs =>
      simp only [combine,cube_add,cube_scale,dotBits,List.map_cons,ih]
      cases b <;> rfl

/-- The L×L concrete Boolean derivative matrix has trivial left kernel.
The exact row/column count follows from one chosen cube per row. -/
theorem triangular_matrix_kernel (r : Nat) (fs : List (Func A))
    (ps : List (List A)) (tri : triangular fs ps) (low : lowZero r fs) :
    ∃ cs : List (Cube A r), cs.length=fs.length ∧
      ∀ bs, bs.length=fs.length →
        (∀ col, col∈cs.map (fun c => fs.map (cubeValue c)) →
          dotBits bs col=false) → allZero bs := by
  obtain ⟨cs,hsize,hsep⟩ := triangular_derivative_basis r fs ps tri low
  refine ⟨cs,hsize,?_⟩
  intro bs hb hz
  apply hsep bs hb
  intro c hc
  rw [cube_matrix_combination]
  exact hz _ (List.mem_map.mpr ⟨c,hc,rfl⟩)

/-- Independence survives quotienting by degree ≤r polynomials:
a combination lying in that subspace has all coefficients zero. -/
theorem triangular_quotient_rank (r : Nat) (fs : List (Func A))
    (ps : List (List A)) (tri : triangular fs ps) (low : lowZero r fs)
    (bs : List Bool) (hb : bs.length=fs.length)
    (terms : List (List A)) (degree : ∀ t, t∈terms → t.length≤r)
    (heq : combine fs bs=polynomial terms) :
    allZero bs := by
  obtain ⟨cs,_,hsep⟩ := triangular_derivative_basis r fs ps tri low
  apply hsep bs hb
  intro c hc
  unfold cubeValue
  rw [heq]
  exact degree_bound_annihilates terms r degree c.dirs c.base c.ndDirs (by rw [c.order]; omega)

end ATG.DerivativeRank
#print axioms ATG.DerivativeRank.triangular_matrix_kernel
#print axioms ATG.DerivativeRank.triangular_quotient_rank
#print axioms ATG.DerivativeRank.triangular_independent
#print axioms ATG.DerivativeRank.derivative_basis
#print axioms ATG.DerivativeRank.triangular_derivative_basis
