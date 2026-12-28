import Lean
namespace NativeWindows1123

abbrev Lit := Nat × Bool
abbrev Clause := List Lit
abbrev CNF := List Clause

-- Raw Paper II token lengths; a valid index is positive unary strokes.
def rawLitLen (l : Lit) := 3*l.1+6
def rawClauseLen : Clause → Nat
  | [] => 6
  | l::c => rawLitLen l + rawClauseLen c
def rawCNFLen : CNF → Nat
  | [] => 0
  | c::f => rawClauseLen c + rawCNFLen f

def digits : Nat → Nat → List Bool
  | 0,_ => []
  | fuel+1,i => if i=0 then [] else (decide (i%2=1))::digits fuel (i/2)

def decode : List Bool → Nat
  | [] => 0
  | b::bs => b.toNat+2*decode bs

theorem digits_decode (fuel i : Nat) (h : i≤fuel) :
    decode (digits fuel i)=i := by
  induction fuel generalizing i with
  | zero =>
    have hi : i=0 := by omega
    subst i
    rfl
  | succ fuel ih =>
    by_cases hi : i=0
    · simp [digits,hi,decode]
    · rw [digits,if_neg hi,decode,ih (i/2) (by omega)]
      by_cases hb : i%2=1
      · simp [hb]; omega
      · simp [hb]; omega

theorem digits_length (fuel i : Nat) : (digits fuel i).length≤fuel := by
  induction fuel generalizing i with
  | zero => exact Nat.le_refl _
  | succ fuel ih =>
    by_cases hi : i=0
    · simp [digits,hi]
    · simp [digits,hi]
      exact ih _

theorem digits_canonical (fuel i : Nat) (h : i≤fuel) (hp : 0<i) :
    (digits fuel i).getLast?=some true := by
  induction fuel generalizing i with
  | zero => omega
  | succ fuel ih =>
    rw [digits,if_neg (by omega)]
    by_cases hh : i/2=0
    · have hi : i=1 := by omega
      subst i
      cases fuel <;> rfl
    · have ht := ih (i/2) (by omega) (by omega)
      rw [List.getLast?_cons,ht]
      rfl

def bin (i : Nat) := digits i i
theorem bin_decode (i : Nat) : decode (bin i)=i :=
  digits_decode i i (Nat.le_refl _)
theorem bin_length (i : Nat) : (bin i).length≤i :=
  digits_length i i

theorem bin_canonical (i : Nat) (h : 0<i) :
    (bin i).getLast?=some true := digits_canonical i i (Nat.le_refl _) h

def rawLit (l : Lit) : List Bool :=
  (if l.2 then [false,true,false] else [false,true,true]) ++
    (List.replicate l.1 [true,false,false]).flatten ++ [true,false,true]
def rawClause : Clause → List Bool
  | [] => [false,false,false,false,false,true]
  | l::c => [false,false,false] ++ (rawLit l) ++ (c.flatMap rawLit) ++ [false,false,true]
def rawCNF (f : CNF) : List Bool := f.flatMap rawClause
theorem repeated_strokes_length (n : Nat) :
    (List.replicate n [true,false,false]).flatten.length=3*n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ,ih]; omega

theorem rawLit_exact_length (l : Lit) : (rawLit l).length=rawLitLen l := by
  cases h:l.2 <;> simp [rawLit,rawLitLen,h] <;> omega

theorem rawClause_exact_length (c : Clause) : (rawClause c).length=rawClauseLen c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    cases c with
    | nil => simp [rawClause,rawClauseLen,rawLit_exact_length]
    | cons a c =>
      simp [rawClause,rawClauseLen,List.flatMap_cons,rawLit_exact_length] at ih ⊢
      omega

theorem rawCNF_exact_length (f : CNF) : (rawCNF f).length=rawCNFLen f := by
  induction f with
  | nil => rfl
  | cons c f ih => simp [rawCNF,List.flatMap_cons,rawCNFLen,rawClause_exact_length] at *; omega

-- The pinned Cslib framing has cost 2*length+1 per framed word.
-- This local implementation follows its public specification.
def framed (w : List Bool) := w.flatMap (fun b=>[true,b]) ++ [false]
def framedLit (l : Lit) := framed (bin l.1) ++ [l.2]
def framedClause : Clause → List Bool
  | [] => []
  | l::c => framed (framedLit l) ++ framedClause c
def framedCNF : CNF → List Bool
  | [] => []
  | c::f => framed (framedClause c) ++ framedCNF f

theorem framed_length (w : List Bool) : (framed w).length=2*w.length+1 := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    simp [framed] at *
    omega

theorem lit_length (l : Lit) : (framedLit l).length=2*(bin l.1).length+2 := by
  simp [framedLit,framed_length]

theorem clause_frame_bound (c : Clause) :
    2*(framedClause c).length+1≤3*rawClauseLen c := by
  induction c with
  | nil => decide
  | cons l c ih =>
    rw [framedClause,List.length_append,framed_length,lit_length,rawClauseLen,rawLitLen]
    have hb := bin_length l.1
    omega

theorem linear_encoding_bound (f : CNF) :
    (framedCNF f).length≤3*rawCNFLen f := by
  induction f with
  | nil => decide
  | cons c f ih =>
    rw [framedCNF,List.length_append,framed_length,rawCNFLen]
    have hb := clause_frame_bound c
    omega

-- Exact gate clauses for the raw CNF target; all local truth preservation
-- is independent of the chosen encoding of wire indices.
def litEval (v : Nat→Bool) (l : Lit) := v l.1 == l.2
def clauseEval (v : Nat→Bool) (c : Clause) := c.any (litEval v)
def cnfEval (v : Nat→Bool) (f : CNF) := f.all (clauseEval v)
-- Paper II assigns exactly one bit through its largest positive index.
-- Cslib uses natural-valued assignments.  The following restricted reads
-- preserve all literals, including repeated and noncontiguous indices.
def finiteWord (v : Nat→Bool) (k : Nat) : List Bool :=
  (List.range k).map (fun j=>v (j+1))
def readWord (w : List Bool) (i : Nat) : Bool :=
  (w[i-1]?).getD false

theorem finite_length (v : Nat→Bool) (k : Nat) :
    (finiteWord v k).length=k := by simp [finiteWord]

theorem finite_read (v : Nat→Bool) (k i : Nat) (hi : 0<i) (hk : i≤k) :
    readWord (finiteWord v k) i=v i := by
  unfold readWord finiteWord
  have hb : i-1 < k := by omega
  simp [hb,show i-1+1=i by omega]

theorem clause_agree {a b : Nat→Bool} {c : Clause}
    (h : ∀ l ∈ c, a l.1=b l.1) : clauseEval a c=clauseEval b c := by
  induction c with
  | nil => rfl
  | cons l c ih =>
    change (litEval a l || clauseEval a c) = (litEval b l || clauseEval b c)
    rw [ih (fun q hq=>h q (by simp [hq]))]
    simp [litEval,h l (by simp)]

theorem formula_agree {a b : Nat→Bool} {f : CNF}
    (h : ∀ c ∈ f, ∀ l ∈ c, a l.1=b l.1) : cnfEval a f=cnfEval b f := by
  induction f with
  | nil => rfl
  | cons c f ih =>
    change (clauseEval a c && cnfEval a f) = (clauseEval b c && cnfEval b f)
    rw [clause_agree (h c (by simp)),ih (fun q hq=>h q (by simp [hq]))]

theorem finite_sat_iff (f : CNF) (k : Nat)
    (h : ∀ c ∈ f, ∀ l ∈ c, 0<l.1 ∧ l.1≤k) :
    (∃ v : Nat→Bool, cnfEval v f=true) ↔
    (∃ w : List Bool, w.length=k ∧ cnfEval (readWord w) f=true) := by
  constructor
  · rintro ⟨v,hv⟩
    refine ⟨finiteWord v k,finite_length _ _,?_⟩
    rw [formula_agree (a:=readWord (finiteWord v k)) (b:=v) (fun c hc l hl=>finite_read v k l.1 (h c hc l hl).1 (h c hc l hl).2)]
    exact hv
  · rintro ⟨w,_,hw⟩
    exact ⟨readWord w,hw⟩

def andClauses (z a b : Nat) : CNF :=
  [[(z,false),(a,true)],[(z,false),(b,true)],[(z,true),(a,false),(b,false)]]
def orClauses (z a b : Nat) : CNF :=
  [[(z,true),(a,false)],[(z,true),(b,false)],[(z,false),(a,true),(b,true)]]
def notClauses (z a : Nat) : CNF :=
  [[(z,true),(a,true)],[(z,false),(a,false)]]

theorem and_exact (v : Nat→Bool) (z a b : Nat) :
    cnfEval v (andClauses z a b)=true ↔ v z=(v a && v b) := by
  cases hz : v z <;> cases ha : v a <;> cases hb : v b <;>
    simp [cnfEval,clauseEval,litEval,andClauses,hz,ha,hb]
theorem or_exact (v : Nat→Bool) (z a b : Nat) :
    cnfEval v (orClauses z a b)=true ↔ v z=(v a || v b) := by
  cases hz : v z <;> cases ha : v a <;> cases hb : v b <;>
    simp [cnfEval,clauseEval,litEval,orClauses,hz,ha,hb]
theorem not_exact (v : Nat→Bool) (z a : Nat) :
    cnfEval v (notClauses z a)=true ↔ v z= !(v a) := by
  cases hz : v z <;> cases ha : v a <;>
    simp [cnfEval,clauseEval,litEval,notClauses,hz,ha]

inductive Gate where
  | andG (z a b : Nat)
  | orG (z a b : Nat)
  | notG (z a : Nat)
def gateCNF : Gate→CNF
  | .andG z a b => andClauses z a b
  | .orG z a b => orClauses z a b
  | .notG z a => notClauses z a
def gateLaw (v : Nat→Bool) : Gate→Prop
  | .andG z a b => v z=(v a && v b)
  | .orG z a b => v z=(v a || v b)
  | .notG z a => v z= !(v a)
theorem gate_exact (v : Nat→Bool) (g : Gate) :
    cnfEval v (gateCNF g)=true ↔ gateLaw v g := by
  cases g with
  | andG z a b => exact and_exact v z a b
  | orG z a b => exact or_exact v z a b
  | notG z a => exact not_exact v z a
def circuitCNF (gs : List Gate) (out : Nat) : CNF :=
  gs.flatMap gateCNF ++ [[(out,true)]]
theorem gate_blocks_exact (v : Nat→Bool) (gs : List Gate) :
    cnfEval v (gs.flatMap gateCNF)=true ↔ ∀ g ∈ gs, gateLaw v g := by
  induction gs with
  | nil => simp [cnfEval]
  | cons g gs ih =>
    simp only [List.flatMap_cons,cnfEval,List.all_append,Bool.and_eq_true,List.mem_cons,forall_eq_or_imp]
    change (cnfEval v (gateCNF g)=true ∧ cnfEval v (gs.flatMap gateCNF)=true) ↔ _
    rw [gate_exact,ih]

theorem circuit_exact (v : Nat→Bool) (gs : List Gate) (out : Nat) :
    cnfEval v (circuitCNF gs out)=true ↔
    (∀ g ∈ gs, gateLaw v g) ∧ v out=true := by
  simp only [circuitCNF,cnfEval,List.all_append,Bool.and_eq_true]
  change (cnfEval v (gs.flatMap gateCNF)=true ∧ cnfEval v [[(out,true)]]=true) ↔ _
  rw [gate_blocks_exact]
  simp [cnfEval,clauseEval,litEval]

-- Scaled Fortnow/Cslib interface: no exact-length padding needed.
def scale (m : Nat) (f : CNF) := max m (framedCNF f).length
theorem scaled_window_bound {m j : Nat} {f : CNF}
    (hm : 3≤m) (hn : rawCNFLen f≤m^j) :
    m≤scale m f ∧ (framedCNF f).length≤scale m f ∧ scale m f≤m^(j+1) := by
  have he := linear_encoding_bound f
  have hp : 3*rawCNFLen f≤m*m^j := Nat.mul_le_mul hm hn
  have hM : m≤m^(j+1) := by
    have hh : m^1≤m^(j+1) := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using hh
  unfold scale
  refine ⟨Nat.le_max_left _ _,Nat.le_max_right _ _,Nat.max_le.mpr ⟨hM,?_⟩⟩
  exact Nat.le_trans he (by rw [Nat.pow_succ]; simpa [Nat.mul_comm] using hp)

theorem scaled_correct (D : Nat→CNF→Bool) (Sat : CNF→Prop) (m j : Nat)
    (hm : 3≤m)
    (window : ∀ n, m≤n → n≤m^(j+1) → ∀ f, (framedCNF f).length≤n → (D n f=true ↔ Sat f))
    (f : CNF) (hl : rawCNFLen f≤m^j) :
    D (scale m f) f=true ↔ Sat f := by
  obtain ⟨hlo,hz,hhi⟩:=scaled_window_bound hm hl
  exact window _ hlo hhi f hz

-- Exact logical form of the finite native-interface bridge.
-- These hypotheses stand for object-theory proofs/axioms about trace
-- construction and the wrapper; the lemma does not supply those proofs.
variable {E F W Z A D K R : Type}
theorem perfect_from_failure_bridge
    (V : F→W→Prop) (g : E→F→W) (Failure : E→F→W→Z→Prop)
    (build : E→F→W→Z)
    (bridge : ∀ e f b, V f b → ¬V f (g e f) → Failure e f b (build e f b))
    (e : E) (noFailure : ∀ f b z, ¬Failure e f b z) :
    ∀ f b, V f b → V f (g e f) := by
  classical
  intro f b hb
  by_cases hg : V f (g e f)
  · exact hg
  · exact False.elim (noFailure f b (build e f b) (bridge e f b hb hg))

theorem conventional_from_perfect
    (V : F→W→Prop) (g : E→F→W)
    (Valid : A→D→K→Prop) (Term : A→D→F→R→Prop)
    (YES NO : R→Prop)
    (code : E→A) (deg : E→D) (rank : E→K) (record : E→F→R)
    (valid : ∀ e, Valid (code e) (deg e) (rank e))
    (terminal : ∀ e f, Term (code e) (deg e) f (record e f))
    (yes : ∀ e f, V f (g e f) → YES (record e f))
    (no : ∀ e f, ¬V f (g e f) → NO (record e f))
    (e : E) (perfect : ∀ f b, V f b → V f (g e f)) :
    ∃ a d k, Valid a d k ∧ ∀ f,
      ∃ r, Term a d f r ∧ ((YES r ∧ ∃ b, V f b) ∨ (NO r ∧ ∀ b, ¬V f b)) := by
  classical
  refine ⟨code e,deg e,rank e,valid e,?_⟩
  intro f
  refine ⟨record e f,terminal e f,?_⟩
  by_cases h : V f (g e f)
  · exact Or.inl ⟨yes e f h,g e f,h⟩
  · exact Or.inr ⟨no e f h,fun b hb=>h (perfect f b hb)⟩

#print axioms digits_decode
#print axioms digits_length
#print axioms digits_canonical
#print axioms bin_canonical
#print axioms rawLit_exact_length
#print axioms rawClause_exact_length
#print axioms rawCNF_exact_length
#print axioms bin_decode
#print axioms bin_length
#print axioms framed_length
#print axioms lit_length
#print axioms clause_frame_bound
#print axioms linear_encoding_bound
#print axioms finite_length
#print axioms finite_read
#print axioms clause_agree
#print axioms formula_agree
#print axioms finite_sat_iff
#print axioms and_exact
#print axioms or_exact
#print axioms not_exact
#print axioms gate_exact
#print axioms gate_blocks_exact
#print axioms circuit_exact
#print axioms scaled_window_bound
#print axioms scaled_correct
#print axioms perfect_from_failure_bridge
#print axioms conventional_from_perfect
end NativeWindows1123
