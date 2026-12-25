import Std

/-!
Paper II: checked finite/logical core of the conditional SAT model argument.
This file deliberately separates (1) ordinary finite/certificate facts,
(2) abstract filter and FP-interface hypotheses, and (3) native/model bridge
obligations. It does not assert axioms of bounded arithmetic or instantiate
the full native compiler, ultrafilter extension, or recursive-oracle construction.
-/
namespace ATG.PaperII

/-! The raw SAT syntax of §3. Positive literal names are unary strokes. -/
abbrev Word := List Bool
structure Literal where
  zeroBasedName : Nat
  positive : Bool
  deriving DecidableEq
abbrev CNF := List (List Literal)

def tokenOpen : Word := [false,false,false]
def tokenClose : Word := [false,false,true]
def tokenPos : Word := [false,true,false]
def tokenNeg : Word := [false,true,true]
def tokenStroke : Word := [true,false,false]
def tokenEnd : Word := [true,false,true]
def encodeLiteral (l : Literal) : Word :=
  (if l.positive then tokenPos else tokenNeg) ++
  (List.replicate (l.zeroBasedName+1) tokenStroke).flatten ++ tokenEnd
def encodeClause (c : List Literal) : Word :=
  tokenOpen ++ (c.map encodeLiteral).flatten ++ tokenClose
def encodeCNF (f : CNF) : Word := (f.map encodeClause).flatten ++ [true]
def clauseWidth (c : List Literal) : Nat :=
  c.foldl (fun m l => max m (l.zeroBasedName+1)) 0
def formulaWidth (f : CNF) : Nat := f.foldl (fun m c => max m (clauseWidth c)) 0
def litTrue (a : Word) (l : Literal) : Bool :=
  match a[l.zeroBasedName]? with
  | none => false
  | some b => b == l.positive
def semanticVerify (f : CNF) (a : Word) : Bool :=
  (a.length == formulaWidth f) && f.all (fun c => c.any (litTrue a))
def rawVerifierGraph (F a : Word) : Prop :=
  ∃ f : CNF, encodeCNF f = F ∧ semanticVerify f a = true

/-- Both physical formula and assignment words use the terminal marker.
    rawVerifierGraph takes the marker-stripped assignment bits. -/
def markedVerifierGraph (F a : Word) : Prop :=
  ∃ bits : Word, bits ++ [true] = a ∧ rawVerifierGraph F bits

theorem emptyCNF_checks : rawVerifierGraph (encodeCNF []) [] := by
  exact ⟨[], rfl, rfl⟩

theorem emptyMarkedCNF_checks : markedVerifierGraph (encodeCNF []) [true] :=
  ⟨[], rfl, emptyCNF_checks⟩

theorem emptyClause_semantic_reject (a : Word) :
    semanticVerify ([[]] : CNF) a = false := by
  simp [semanticVerify]

/-! The checker graph for the capped ordinary comparison recurrence (§3). -/
def cappedValue (b t : Nat) : Nat → Nat
  | 0 => 1
  | n+1 => min t (b * cappedValue b t n)

theorem cappedValue_eq (b t n : Nat) (hb : 1 ≤ b) (ht : 1 ≤ t) :
    cappedValue b t n = min t (b^n) := by
  induction n with
  | zero => simp [cappedValue, Nat.min_eq_right ht]
  | succ n ih =>
      rw [cappedValue, ih]
      by_cases h : b^n ≤ t
      · rw [Nat.min_eq_right h, Nat.pow_succ, Nat.mul_comm (b^n) b]
      · have ht' : t ≤ b^n := Nat.le_of_lt (Nat.lt_of_not_ge h)
        rw [Nat.min_eq_left ht', Nat.pow_succ, Nat.mul_comm (b^n) b]
        have h1 : t ≤ b*t := by
          calc t = 1*t := by simp
               _ ≤ b*t := Nat.mul_le_mul_right t hb
        have h2 : t ≤ b*(b^n) := Nat.le_trans h1 (Nat.mul_le_mul_left b ht')
        rw [Nat.min_eq_left h1, Nat.min_eq_left h2]

theorem capped_clock_iff (b t n : Nat) (hb : 1 ≤ b) (ht : 1 ≤ t) :
    cappedValue b t n = t ↔ t ≤ b^n := by
  rw [cappedValue_eq b t n hb ht]
  exact ⟨fun h => by
    have hh : min t (b^n) ≤ b^n := Nat.min_le_right _ _
    rwa [h] at hh, Nat.min_eq_left⟩


/- The semantic formula skeleton of §3, for an arbitrary represented domain.
   No theorem below identifies these parameters with a compiled native model:
   soundness, actual first-terminal checks and the two arithmetic models
   remain independent formalization obligations. -/
structure DecisionSyntax (Machine Number Raw Trace Clock : Type) where
  positiveDegree : Number → Prop
  marked : Raw → Prop
  validCode : Machine → Prop
  verifying : Raw → Raw → Prop
  firstTerminal : Machine → Number → Raw → Number → Trace → Clock → Prop
  yes : Trace → Prop
  no : Trace → Prop

def TotalDecisionStatement
    {Machine Number Raw Trace Clock : Type}
    (D : DecisionSyntax Machine Number Raw Trace Clock) : Prop :=
  ∃ A d, D.positiveDegree d ∧ D.validCode A ∧
    ∀ F, D.marked F →
      ∃ t z w, D.firstTerminal A d F t z w ∧
        ((D.yes z ∧ ∃ a, D.verifying F a) ∨
          (D.no z ∧ ¬ ∃ a, D.verifying F a))

/-! Proper ultrafilter interface: hypotheses are not global axioms.
Every use of the ultrafilter property below is explicit. -/
structure Large (I : Type) where
  mem : (I → Prop) → Prop
  whole : mem (fun _ => True)
  proper : ¬ mem (fun _ => False)
  mono : ∀ {s t : I → Prop}, (∀ i, s i → t i) → mem s → mem t
  inter : ∀ {s t : I → Prop}, mem s → mem t → mem (fun i => s i ∧ t i)
  split : ∀ {s t : I → Prop}, mem (fun i => s i ∨ t i) → mem s ∨ mem t

namespace Large
variable {I : Type} (U : Large I)
theorem not_both {p : I → Prop} (hp : U.mem p)
    (hn : U.mem (fun x => ¬p x)) : False := by
  apply U.proper
  exact U.mono (fun _ h => h.2 h.1) (U.inter hp hn)

theorem all_list {K : Type} (l : List K) (s : K → I → Prop)
    (h : ∀ k ∈ l, U.mem (s k)) :
    U.mem (fun x => ∀ k ∈ l, s k x) := by
  induction l with
  | nil => exact U.mono (fun _ _ k hk => by simp at hk) U.whole
  | cons k rest ih =>
      have h0 : U.mem (s k) := h k (by simp)
      have h1 : U.mem (fun x => ∀ j ∈ rest, s j x) :=
        ih (fun j hj => h j (by simp [hj]))
      apply U.mono _ (U.inter h0 h1)
      intro x hx j hj
      rcases List.mem_cons.mp hj with rfl | hmem
      · exact hx.1
      · exact hx.2 j hmem
end Large

/-! Exact representative LCC polarity conditions (§4, thm:lcc core). -/
section LCC
variable {I W : Type} (U : Large I)
variable (g h : Nat → I → W) (V : W → W → Bool) (R : I → W → W → Bool)
def Positive (i : Nat) : Prop := ∃ j, U.mem (fun x => V (g i x) (h j x) = true)
def Negative (i : Nat) : Prop := ∃ l, U.mem (fun x => R x (g i x) (h l x) = true)
def Compatible : Prop := ∀ i j l, U.mem
  (fun x => ¬(V (g i x) (h j x) = true ∧ R x (g i x) (h l x) = true))
def Coverage : Prop := ∀ i, ∃ a b, U.mem
  (fun x => V (g i x) (h a x) = true ∨ R x (g i x) (h b x) = true)
def LCC : Prop := Compatible U g h V R ∧ Coverage U g h V R

theorem compatible_no_both (hc : Compatible U g h V R)
    (i : Nat) : ¬(Positive U g h V i ∧ Negative U g h R i) := by
  rintro ⟨⟨j,hj⟩,⟨l,hl⟩⟩
  exact U.not_both (U.inter hj hl) (hc i j l)

theorem coverage_polarity (hc : Coverage U g h V R)
    (i : Nat) : Positive U g h V i ∨ Negative U g h R i := by
  rcases hc i with ⟨a,b,hab⟩
  rcases U.split hab with hp | hn
  · exact Or.inl ⟨a,hp⟩
  · exact Or.inr ⟨b,hn⟩

theorem lcc_gives_exact_polarities (hc : LCC U g h V R) (i : Nat) :
    (Positive U g h V i ∨ Negative U g h R i) ∧
      ¬(Positive U g h V i ∧ Negative U g h R i) :=
  ⟨coverage_polarity U g h V R hc.2 i, compatible_no_both U g h V R hc.1 i⟩


theorem exact_polarities_give_lcc
    (hc : ∀ i, (Positive U g h V i ∨ Negative U g h R i) ∧
      ¬(Positive U g h V i ∧ Negative U g h R i)) :
    LCC U g h V R := by
  constructor
  · intro i j l
    have hall : U.mem (fun x =>
      (V (g i x) (h j x) = true ∧ R x (g i x) (h l x) = true) ∨
      ¬(V (g i x) (h j x) = true ∧ R x (g i x) (h l x) = true)) :=
      U.mono (fun _ _ => Classical.em _) U.whole
    rcases U.split hall with hb | hn
    · have hp : Positive U g h V i := ⟨j,U.mono (fun _ hx => hx.1) hb⟩
      have hneg : Negative U g h R i := ⟨l,U.mono (fun _ hx => hx.2) hb⟩
      exact False.elim ((hc i).2 ⟨hp,hneg⟩)
    · exact hn
  · intro i
    rcases (hc i).1 with ⟨j,hj⟩ | ⟨l,hl⟩
    · exact ⟨j,j,U.mono (fun _ hx => Or.inl hx) hj⟩
    · exact ⟨l,l,U.mono (fun _ hx => Or.inr hx) hl⟩

theorem lcc_iff_exact_polarities :
    LCC U g h V R ↔
      ∀ i, (Positive U g h V i ∨ Negative U g h R i) ∧
        ¬(Positive U g h V i ∧ Negative U g h R i) :=
  ⟨lcc_gives_exact_polarities U g h V R,exact_polarities_give_lcc U g h V R⟩

/- A finite ordinary priority list. None means continue, not terminal NO. -/
def firstVerdict : List (Option Bool) → Option Bool
  | [] => none
  | some b :: _ => some b
  | none :: rest => firstVerdict rest

theorem firstVerdict_some_mem {l : List (Option Bool)} {b : Bool}
    (h : firstVerdict l = some b) : some b ∈ l := by
  induction l with
  | nil => simp [firstVerdict] at h
  | cons a rest ih =>
      cases a with
      | none => exact List.mem_cons_of_mem _ (ih h)
      | some c =>
          simp [firstVerdict] at h
          subst c
          simp

theorem firstVerdict_exists_of_mem {l : List (Option Bool)} {b : Bool}
    (h : some b ∈ l) : ∃ c, firstVerdict l = some c := by
  induction l with
  | nil => simp at h
  | cons a rest ih =>
      cases a with
      | none =>
        have hm : some b ∈ rest := by simpa using h
        simpa [firstVerdict] using ih hm
      | some c => exact ⟨c, rfl⟩

theorem firstVerdict_correct {l : List (Option Bool)} {target : Bool}
    (h : some target ∈ l)
    (sound : ∀ c, some c ∈ l → c = target) :
    firstVerdict l = some target := by
  obtain ⟨c,hc⟩ := firstVerdict_exists_of_mem h
  have he := sound c (firstVerdict_some_mem hc)
  simpa [he] using hc

variable [DecidableEq W]
def candidate (i : Nat) (p : Nat × Nat) (x : I) : Option Bool :=
  if g p.1 x = g i x then
    if V (g i x) (h p.2 x) then some true
    else if R x (g i x) (h p.2 x) then some false else none
  else none

theorem positive_prefix (hc : Compatible U g h V R) (i a : Nat)
    (ha : U.mem (fun x => V (g i x) (h a x) = true))
    (l : List (Nat × Nat)) (hin : (i,a) ∈ l) :
    U.mem (fun x => firstVerdict (l.map (fun p => candidate g h V R i p x)) = some true) := by
  have hguards := U.all_list l
    (fun p x => ¬(V (g i x) (h a x) = true ∧ R x (g i x) (h p.2 x) = true))
    (fun p _ => hc i a p.2)
  apply U.mono _ (U.inter ha hguards)
  intro x hx
  apply firstVerdict_correct
  · apply List.mem_map.mpr
    exact ⟨(i,a),hin,by simp [candidate, hx.1]⟩
  · intro c cm
    obtain ⟨p,hp,hc'⟩ := List.mem_map.mp cm
    cases p with
    | mk j k =>
      by_cases he : g j x = g i x
      · by_cases hv : V (g i x) (h k x) = true
        · simpa [candidate, he, hv] using hc'.symm
        · have hr : R x (g i x) (h k x) ≠ true := fun hr => hx.2 (j,k) hp ⟨hx.1, hr⟩
          simp [candidate, he, hv, hr] at hc'
      · simp [candidate, he] at hc'

theorem negative_prefix (hc : Compatible U g h V R) (i b : Nat)
    (hb : U.mem (fun x => R x (g i x) (h b x) = true))
    (l : List (Nat × Nat)) (hin : (i,b) ∈ l) :
    U.mem (fun x => firstVerdict (l.map (fun p => candidate g h V R i p x)) = some false) := by
  have hguards := U.all_list l
    (fun p x => ¬(V (g i x) (h p.2 x) = true ∧ R x (g i x) (h b x) = true))
    (fun p _ => hc i p.2 b)
  apply U.mono _ (U.inter hb hguards)
  intro x hx
  apply firstVerdict_correct
  · apply List.mem_map.mpr
    have hv : V (g i x) (h b x) ≠ true := fun hv => hx.2 (i,b) hin ⟨hv,hx.1⟩
    exact ⟨(i,b),hin,by simp [candidate, hv, hx.1]⟩
  · intro c cm
    obtain ⟨p,hp,hc'⟩ := List.mem_map.mp cm
    cases p with
    | mk j k =>
      have hv : V (g i x) (h k x) ≠ true := fun hv => hx.2 (j,k) hp ⟨hv,hx.1⟩
      by_cases he : g j x = g i x
      · by_cases hr : R x (g i x) (h k x) = true
        · simpa [candidate,he,hv,hr] using hc'.symm
        · simp [candidate,he,hv,hr] at hc'
      · simp [candidate,he] at hc'

/- Full finite-list Boolean polarity, still not the compiled native machine. -/
theorem lcc_finite_prefix (hc : LCC U g h V R) (i : Nat) :
    ∃ a b, ∃ verdict : Bool,
      (verdict = true ↔ Positive U g h V i) ∧
      ∀ l : List (Nat × Nat), (i,a) ∈ l → (i,b) ∈ l →
        U.mem (fun x => firstVerdict (l.map (fun p => candidate g h V R i p x)) = some verdict) := by
  rcases hc.2 i with ⟨a,b,hab⟩
  rcases U.split hab with hp | hn
  · refine ⟨a,b,true,⟨fun _ => ⟨a,hp⟩,fun _ => rfl⟩,?_⟩
    intro l ha _
    exact positive_prefix U g h V R hc.1 i a hp l ha
  · refine ⟨a,b,false,?_,?_⟩
    · constructor
      · intro hf
        cases hf
      · intro hp
        exact False.elim (compatible_no_both U g h V R hc.1 i ⟨hp,⟨b,hn⟩⟩)
    · intro l _ hb
      exact negative_prefix U g h V R hc.1 i b hn l hb
end LCC

/-! Abstract actual-FP closure interfaces for the witness reduction criterion.
Allowed functions represent the specified resource class, not all functions.
The closure field below must be justified by the ordinary FP implementation.
-/
section Reduction
variable {I W : Type}
structure FPInterface (I W : Type) where
  routine : (I → W) → Prop
  transformer : (I → W → W) → Prop
  pGuard : (I → Prop) → Prop
  appClosed : ∀ {t h}, transformer t → routine h → routine (fun x => t x (h x))

variable (U : Large I) (P : FPInterface I W) (V : W → W → Bool)

def HasWitness (f : I → W) : Prop :=
  ∃ h : I → W, P.routine h ∧ U.mem (fun x => V (f x) (h x) = true)

def Reduces (f a : I → W) : Prop :=
  ∃ s : I → Prop, ∃ t : I → W → W,
    P.pGuard s ∧ U.mem s ∧ P.transformer t ∧
    ∀ x w, s x → V (f x) w = true → V (a x) (t x w) = true

theorem reduction_preserves_witness {f a : I → W}
    (r : Reduces U P V f a) (hf : HasWitness U P V f) :
    HasWitness U P V a := by
  rcases r with ⟨s,t,_,hs,ht,ok⟩
  rcases hf with ⟨h,hh,hw⟩
  exact ⟨fun x => t x (h x),P.appClosed ht hh,
    U.mono (fun x hx => ok x (h x) hx.1 hx.2) (U.inter hs hw)⟩

theorem reduction_preserves_negative {f a : I → W}
    (r : Reduces U P V f a) (ha : ¬ HasWitness U P V a) :
    ¬ HasWitness U P V f :=
  fun hf => ha (reduction_preserves_witness U P V r hf)

/- Exact finite selector primitive used by witness-extension reverse direction. -/
def firstValid (V : W → W → Bool) (a : W) (dummy : W) : List W → W
  | [] => dummy
  | w :: ws => if V a w then w else firstValid V a dummy ws

theorem firstValid_verifies (a dummy : W) (l : List W)
    (hw : ∃ w ∈ l, V a w = true) : V a (firstValid V a dummy l) = true := by
  induction l with
  | nil => simp at hw
  | cons w ws ih =>
      by_cases hv : V a w = true
      · simp [firstValid, hv]
      · rcases hw with ⟨k,hk,hkv⟩
        rcases List.mem_cons.mp hk with rfl | hk'
        · exact False.elim (hv hkv)
        · simp [firstValid,hv,ih ⟨k,hk',hkv⟩]

def portfolio (a : I → W) (dummy : W) (l : List (I → W → W)) : I → W → W :=
  fun x w => firstValid V (a x) dummy (l.map (fun h => h x w))

/- thm:extension reverse local obstruction, *not* the ultrafilter existence.
A finite portfolio whose genuine verifier succeeds for every source witness on
one actual guard gives a genuine admissible reduction on that guard. -/
theorem finite_portfolio_obstruction (f a : I → W) (s : I → Prop)
    (dummy : W) (l : List (I → W → W))
    (hg : P.pGuard s) (hl : U.mem s)
    (hfp : P.transformer (portfolio V a dummy l))
    (hcover : ∀ x w, s x → V (f x) w = true →
      ∃ t ∈ l, V (a x) (t x w) = true) :
    Reduces U P V f a := by
  refine ⟨s,portfolio V a dummy l,hg,hl,hfp,?_⟩
  intro x w hs hw
  rcases hcover x w hs hw with ⟨t,ht,hv⟩
  apply firstValid_verifies V (a x) dummy
  exact ⟨t x w,List.mem_map.mpr ⟨t,ht,rfl⟩,hv⟩

/- thm:multianchor finite disjunction projection.  The explicit map law is
a proof obligation for the native CNF selector construction, not global truth
of a semantic negative certificate. -/
def FiniteTargets (I W : Type) := List (I → W)
theorem finite_protected_disjunction_negative
    (bs : List (I → W)) (d : I → W)
    (proj : I → W → W)
    (projFP : P.transformer proj)
    (hproj : ∀ x w, V (d x) w = true → ∃ b ∈ bs, V (b x) (proj x w) = true)
    (hnegs : ∀ b ∈ bs, ¬ HasWitness U P V b) :
    ¬ HasWitness U P V d := by
  intro hd
  rcases hd with ⟨h,hh,hw⟩
  let p := fun x => proj x (h x)
  have hp : P.routine p := P.appClosed projFP hh
  have hall : U.mem (fun x => ∀ b ∈ bs, ¬ V (b x) (p x) = true) := by
    apply U.all_list
    intro b hb
    have hneg : ¬ U.mem (fun x => V (b x) (p x) = true) :=
      fun hv => hnegs b hb ⟨p,hp,hv⟩
    have htot : U.mem (fun x => V (b x) (p x) = true ∨ ¬ V (b x) (p x) = true) :=
      U.mono (fun _ _ => Classical.em _) U.whole
    exact (U.split htot).resolve_left hneg
  apply U.proper
  apply U.mono _ (U.inter hw hall)
  intro x hx
  rcases hproj x (h x) hx.1 with ⟨b,hb,hv⟩
  exact hx.2 b hb hv
end Reduction



/-! thm:extension forward obstruction under a P-type carrying projection,
    with explicit closure for specializing a transformer to the new witness. -/
theorem reduction_blocks_protected_extension
    {I J W : Type} (U : Large I) (U' : Large J)
    (P : FPInterface I W) (P' : FPInterface J W) (V : W → W → Bool)
    (f a : I → W) (π : J → I) (w : J → W)
    (preserveGuards : ∀ s, P.pGuard s → U.mem s →
      U'.mem (fun y => s (π y)))
    (substitute : ∀ t, P.transformer t →
      P'.routine (fun y => t (π y) (w y)))
    (actualWitness : U'.mem (fun y => V (f (π y)) (w y) = true))
    (keepNegative : ¬ HasWitness U' P' V (fun y => a (π y)))
    (r : Reduces U P V f a) : False := by
  obtain ⟨s,t,hs,hu,ht,hok⟩ := r
  apply keepNegative
  exact ⟨fun y => t (π y) (w y), substitute t ht,
    U'.mono (fun y hy => hok (π y) (w y) hy.1 hy.2)
      (U'.inter (preserveGuards s hs hu) actualWitness)⟩

/- A fixed specialized old nonreduction cannot admit an actual old reduction.
   This is the specialization step needed in thm:cone; the finite diagram
   construction and actual FP substitutions are separate obligations. -/
theorem nonreduction_excludes_specialized_acceptance
    {I W : Type} (U : Large I) (P : FPInterface I W) (V : W → W → Bool)
    (f a : I → W) (s : I → Prop) (t : I → W → W)
    (noRed : ¬ Reduces U P V f a) (pg : P.pGuard s)
    (tfp : P.transformer t)
    (global : ∀ x w, s x → V (f x) w = true → V (a x) (t x w) = true) :
    ¬ U.mem s :=
  fun hs => noRed ⟨s,t,pg,hs,tfp,global⟩

/- cor:strictcone exact order argument.  Reflecting old comparisons and
   constructing the new lower degree are hypotheses, not assumed conclusions. -/
theorem strict_cone_of_no_least
    {D E : Type} (oldLe : D → D → Prop) (newLe : E → E → Prop)
    (emb : D → E) (G : E) (negative : D → Prop)
    (newTrans : ∀ x y z, newLe x y → newLe y z → newLe x z)
    (reflect : ∀ x y, newLe (emb x) (emb y) → oldLe x y)
    (lower : ∀ d, negative d → newLe G (emb d))
    (noLeast : ¬ ∃ d, negative d ∧ ∀ e, negative e → oldLe d e) :
    ∀ d, negative d → ¬ newLe (emb d) G := by
  intro d hd hback
  apply noLeast
  refine ⟨d,hd,?_⟩
  intro e he
  exact reflect d e (newTrans (emb d) G (emb e) hback (lower e he))

/- Hard-input finite-portfolio argument.  NoUniformSearch is the exact
   ordinary search hypothesis used here.  The standard link from P≠NP
   to it and actual FP closure under hardwiring are separate obligations. -/
section HardInput
variable (V : Word → Word → Bool) (FP : (Word → Word) → Prop)

def NoUniformSearch : Prop :=
  ¬ ∃ h, FP h ∧ ∀ x, (∃ w, V x w = true) → V x (h x) = true

def runPortfolio (dummy : Word) (l : List (Word → Word)) (x : Word) : Word :=
  firstValid V x dummy (l.map (fun h => h x))

theorem hard_portfolio_unbounded (dummy : Word)
    (noSolver : NoUniformSearch V FP)
    (finitePortfolioFP : ∀ l, (∀ h ∈ l, FP h) → FP (runPortfolio V dummy l))
    (smallHardwire : ∀ h : Word → Word, ∀ n : Nat, FP h →
      ∃ h', FP h' ∧
        (∀ x, x.length ≤ n → (∃ w, V x w = true) → V x (h' x) = true) ∧
        (∀ x, n < x.length → h' x = h x))
    (l : List (Word → Word)) (hl : ∀ h ∈ l, FP h) (n : Nat) :
    ∃ x, n < x.length ∧ (∃ w, V x w = true) ∧
      ∀ h ∈ l, V x (h x) ≠ true := by
  classical
  by_cases hex : ∃ x, n < x.length ∧ (∃ w, V x w = true) ∧
        ∀ h ∈ l, V x (h x) ≠ true
  · exact hex
  · obtain ⟨h',hh',hshort,hlong⟩ := smallHardwire
        (runPortfolio V dummy l) n (finitePortfolioFP l hl)
    apply False.elim
    apply noSolver
    refine ⟨h',hh',?_⟩
    intro x hx
    by_cases hn : x.length ≤ n
    · exact hshort x hn hx
    · have hgt : n < x.length := by omega
      rw [hlong x hgt]
      apply firstValid_verifies V x dummy
      by_cases hs : ∃ h ∈ l, V x (h x) = true
      · obtain ⟨h,hm,hv⟩ := hs
        exact ⟨h x,List.mem_map.mpr ⟨h,hm,rfl⟩,hv⟩
      · exact False.elim (hex ⟨x,hgt,hx,fun h hm hv => hs ⟨h,hm,hv⟩⟩)
end HardInput

/-! The finite-index selection and conflict guard from thm:anchor. -/
namespace Large
variable {I : Type} (U : Large I)
theorem finite_index {E : I → Prop} (r : I → Nat) (n : Nat)
    (h : U.mem (fun x => E x ∧ r x < n)) :
    ∃ k, k < n ∧ U.mem (fun x => E x ∧ r x = k) := by
  induction n with
  | zero =>
      exact False.elim (U.proper (U.mono (fun _ hx => Nat.not_lt_zero _ hx.2) h))
  | succ n ih =>
      have hh : U.mem (fun x => (E x ∧ r x < n) ∨ (E x ∧ r x = n)) :=
        U.mono (fun x hx => by
          by_cases hl : r x < n
          · exact Or.inl ⟨hx.1,hl⟩
          · exact Or.inr ⟨hx.1,by omega⟩) h
      rcases U.split hh with hlt | heq
      · obtain ⟨k,hk,hm⟩ := ih hlt
        exact ⟨k,by omega,hm⟩
      · exact ⟨n,Nat.lt_succ_self n,heq⟩
end Large

section Anchor
variable {I W : Type}
variable (U : Large I) (P : FPInterface I W)
variable (V : W → W → Bool) (a : I → W)
variable (g h : Nat → I → W)
variable (R : I → W → W → Bool)
variable (Q : Nat → I → W → W → Bool)
variable (T : Nat → I → W → W → W → W)
variable (index : W → Nat) (cert : W → W)
variable (blacklisted : Nat → I → Prop)

def GloballyAdmissible (r : Nat) : Prop :=
  ∀ x f c w, Q r x f c = true → V f w = true →
      V (a x) (T r x f c w) = true

def CheckerCompatible : Prop :=
  ∀ i j l, U.mem (fun x =>
    ¬(V (g i x) (h j x) = true ∧ R x (g i x) (h l x) = true))

/- Exact finite guard proof.  The hypotheses below are the native checker's
claimed local obligations and eventual blacklist detection.  Its actual
program/FP verification is a separate remaining task. -/
theorem blacklist_compatibility
    (aneg : ¬ HasWitness U P V a)
    (invalid_eventually : ∀ r, ¬ GloballyAdmissible V a Q T r →
      U.mem (blacklisted r))
    (acceptCheck : ∀ x f c, R x f c = true →
      Q (index c) x f (cert c) = true ∧ ¬ blacklisted (index c) x)
    (firstGuard : ∀ x f c j, R x f c = true → V f (h j x) = true → index c < j)
    (fpTransform : ∀ r i j l, P.routine
      (fun x => T r x (g i x) (cert (h l x)) (h j x))) :
    CheckerCompatible U V g h R := by
  intro i j l
  let E : I → Prop := fun x =>
    V (g i x) (h j x) = true ∧ R x (g i x) (h l x) = true
  have hall : U.mem (fun x => E x ∨ ¬E x) :=
    U.mono (fun _ _ => Classical.em _) U.whole
  rcases U.split hall with hconf | hsafe
  · have hsmall : U.mem (fun x => E x ∧ index (h l x) < j) :=
      U.mono (fun x hx => ⟨hx,firstGuard x (g i x) (h l x) j hx.2 hx.1⟩) hconf
    obtain ⟨r,_,hr⟩ := U.finite_index (fun x => index (h l x)) j hsmall
    have haccept : U.mem (fun x =>
      Q r x (g i x) (cert (h l x)) = true ∧
      ¬ blacklisted r x ∧ V (g i x) (h j x) = true) := by
      apply U.mono _ hr
      intro x hx
      obtain ⟨hq,hn⟩ := acceptCheck x (g i x) (h l x) hx.1.2
      rw [hx.2] at hq hn
      exact ⟨hq,hn,hx.1.1⟩
    by_cases hrvalid : GloballyAdmissible V a Q T r
    · have hnew : U.mem (fun x => V (a x)
          (T r x (g i x) (cert (h l x)) (h j x)) = true) :=
        U.mono (fun x hx => hrvalid x (g i x) (cert (h l x)) (h j x) hx.1 hx.2.2) haccept
      exact False.elim (aneg ⟨_,fpTransform r i j l,hnew⟩)
    · exact False.elim (U.not_both (invalid_eventually r hrvalid)
        (U.mono (fun _ hx => hx.2.1) haccept))
  · exact hsafe

/- thm:anchor coverage proof once the exact fixed-index certificates can be
   constructed by actual FP routines.  The total native compiler is not assumed. -/
theorem anchor_certificate_coverage
    (enumerates : ∀ w, P.routine w → ∃ j, h j = w)
    (cofinal : ∀ i, ¬ HasWitness U P V (g i) →
      ∃ r k, GloballyAdmissible V a Q T r ∧
        U.mem (fun x => Q r x (g i x) (h k x) = true))
    (routineFP : ∀ j, P.routine (h j))
    (validNeverListed : ∀ r, GloballyAdmissible V a Q T r → ∀ x, ¬ blacklisted r x)
    (build : ∀ r i k, ∃ l, ∀ x,
      Q r x (g i x) (h k x) = true →
      ¬ blacklisted r x →
      (∀ j, j ≤ r → V (g i x) (h j x) ≠ true) →
      R x (g i x) (h l x) = true) :
    ∀ i, ∃ b, U.mem (fun x => V (g i x) (h b x) = true) ∨
         U.mem (fun x => R x (g i x) (h b x) = true) := by
  intro i
  by_cases hp : HasWitness U P V (g i)
  · obtain ⟨w,hw,hm⟩ := hp
    obtain ⟨j,hj⟩ := enumerates w hw
    exact ⟨j,Or.inl (by rw [hj]; exact hm)⟩
  · obtain ⟨r,k,hr,hq⟩ := cofinal i hp
    obtain ⟨l,hl⟩ := build r i k
    have hf : ∀ j, U.mem (fun x => V (g i x) (h j x) ≠ true) := by
      intro j
      have he : U.mem (fun x => V (g i x) (h j x) = true ∨
                                    ¬ V (g i x) (h j x) = true) :=
        U.mono (fun _ _ => Classical.em _) U.whole
      exact (U.split he).resolve_left (fun hj => hp ⟨h j,routineFP j,hj⟩)
    have hall : U.mem (fun x => ∀ j ∈ List.range (r+1),
      V (g i x) (h j x) ≠ true) := U.all_list (List.range (r+1)) _ (fun j _ => hf j)
    refine ⟨l,Or.inr ?_⟩
    apply U.mono _ (U.inter hq hall)
    intro x hx
    apply hl x hx.1 (validNeverListed r hr x)
    intro j hj
    exact hx.2 j (List.mem_range.mpr (Nat.lt_succ_of_le hj))
end Anchor

/-! PCM learner's record-high lemma (elementary arithmetic part only).
These definitions deliberately do not claim the native learner exists. -/
section Records

def InfiniteOn (S : Nat → Prop) : Prop := ∀ n, ∃ m, n < m ∧ S m
def StrictRecord (K : Nat → Nat) (S : Nat → Prop) (m : Nat) : Prop :=
  S m ∧ ∀ j, j < m → S j → K j < K m

def EventuallyBounded (K : Nat → Nat) (S : Nat → Prop) : Prop :=
  ∃ n B, ∀ m, n ≤ m → S m → K m ≤ B

theorem record_onset (K : Nat → Nat) (S : Nat → Prop) (m : Nat)
    (h : S m) (hr : ∀ j, j < m → S j → K j < K m) :
    StrictRecord K S m := ⟨h, hr⟩


theorem initial_bound (K : Nat → Nat) (n : Nat) :
    ∃ B, ∀ j, j ≤ n → K j ≤ B := by
  induction n with
  | zero =>
      refine ⟨K 0,?_⟩
      intro j hj
      have : j=0 := by omega
      subst j
      exact Nat.le_refl _
  | succ n ih =>
      rcases ih with ⟨B,hB⟩
      refine ⟨max B (K (n+1)),?_⟩
      intro j hj
      by_cases h : j ≤ n
      · exact Nat.le_trans (hB j h) (Nat.le_max_left _ _)
      · have he : j=n+1 := by omega
        subst j
        exact Nat.le_max_right _ _

theorem bounded_least (P : Nat → Prop) (n : Nat) (hn : P n) :
    ∃ m, m ≤ n ∧ P m ∧ ∀ j, j < m → ¬ P j := by
  classical
  induction n with
  | zero =>
      exact ⟨0,Nat.le_refl _,hn,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩
  | succ n ih =>
      by_cases hbefore : ∃ j, j ≤ n ∧ P j
      · -- ordinary finite minimum search, using a bounded witness rather than Nat.find
        have H : ∀ j, j ≤ n → P j →
            ∃ m, m ≤ n ∧ P m ∧ ∀ k, k < m → ¬ P k := by
          intro j hj hp
          -- use strong recursion on the witness j
          induction j using Nat.strongRecOn with
          | ind j rec =>
            by_cases early : ∃ k, k < j ∧ P k
            · obtain ⟨k,hk,hpk⟩ := early
              exact rec k hk (by omega) hpk
            · exact ⟨j,hj,hp,fun k hk hpk => early ⟨k,hk,hpk⟩⟩
        obtain ⟨j,hj,hpj⟩ := hbefore
        obtain ⟨m,hm,hpm,hminimal⟩ := H j hj hpj
        exact ⟨m,by omega,hpm,hminimal⟩
      · refine ⟨n+1,Nat.le_refl _,hn,?_⟩
        intro j hj hp
        exact hbefore ⟨j,by omega,hp⟩

/-- Valid spec's progress unbounded along its actual neighborhood implies
    infinitely many strict record permits. -/
theorem unbounded_progress_records (K : Nat → Nat) (S : Nat → Prop)
    (hu : ∀ B, ∃ m, S m ∧ B < K m) :
    InfiniteOn (StrictRecord K S) := by
  intro n
  obtain ⟨B,hB⟩ := initial_bound K n
  obtain ⟨j,hj,hv⟩ := hu B
  obtain ⟨m,_,hm,hmin⟩ := bounded_least (fun t => S t ∧ B < K t) j ⟨hj,hv⟩
  have hmgt : n < m := by
    by_cases he : n < m
    · exact he
    · have hb := hB m (by omega)
      omega
  refine ⟨m,hmgt,hm.1,?_⟩
  intro k hk hs
  have hh : ¬ B < K k := fun h => hmin k hk ⟨hs,h⟩
  omega

theorem infinite_records_unbounded_after (K : Nat → Nat) (S : Nat → Prop)
    (hi : InfiniteOn (StrictRecord K S)) (n B : Nat) :
    ∃ m, n < m ∧ StrictRecord K S m ∧ B ≤ K m := by
  induction B with
  | zero =>
    obtain ⟨m,hm,hrec⟩ := hi n
    exact ⟨m,hm,hrec,Nat.zero_le _⟩
  | succ B ih =>
    obtain ⟨m,hm,hrec,hB⟩ := ih
    obtain ⟨j,hj,hrec'⟩ := hi m
    have hlt := hrec'.2 m hj hrec.1
    exact ⟨j,by omega,hrec',by omega⟩

/-- The invalid/unresolved spec's eventual bounded progress rules out
    infinitely many strict record permits. -/
theorem bounded_progress_finite_records (K : Nat → Nat) (S : Nat → Prop)
    (hb : EventuallyBounded K S) :
    ¬ InfiniteOn (StrictRecord K S) := by
  intro hi
  obtain ⟨n,B,hbound⟩ := hb
  obtain ⟨m,hm,hrec,hK⟩ := infinite_records_unbounded_after K S hi n (B+1)
  have hle := hbound m (Nat.le_of_lt hm) hrec.1
  omega

end Records


/- PCM and IO-US: partial count output is a semantic Option Nat, with
the actual partial-computability predicate explicit.  None means no numeric
halting output.  No convergence is required on an empty conflict row. -/
section PCM
variable {W : Type}
variable (V : W → W → Bool) (FP : (Nat → W) → Prop)
variable (PSet : (Nat → Prop) → Prop)
variable (h : Nat → Nat → W)
variable (PartialComputable : (Nat → Option Nat) → Prop)

def IOUS : Prop :=
  ∀ g, FP g → InfiniteOn (fun m => ∃ w, V (g m) w = true) →
    ∃ j, InfiniteOn (fun m => V (g m) (h j m) = true)

def CountModulus (g : Nat → W) (S : Nat → Prop)
    (b : Nat → Option Nat) : Prop :=
  ∀ j, (∃ m, S m ∧ V (g m) (h j m) = true) →
    ∃ B, b j = some B ∧ ∃ ls : List Nat,
      ls.Nodup ∧ ls.length ≤ B ∧
      ∀ m, S m → V (g m) (h j m) = true → m ∈ ls

def PCM : Prop :=
  ∀ g, FP g → ∀ S, PSet S → InfiniteOn S →
    (∃ j, InfiniteOn (fun m => S m ∧ V (g m) (h j m) = true)) ∨
    ∃ S' b, PSet S' ∧ InfiniteOn S' ∧ (∀ m, S' m → S m) ∧
      PartialComputable b ∧ CountModulus V h g S' b

/-- IO-US implies the actual partial-count logical property, under explicit
    FP/P closure for ordinary masking and finite initial-tail deletion. -/
theorem ioUS_implies_pcm
    (io : IOUS V FP h)
    (mask : (Nat → Prop) → (Nat → W) → Nat → W)
    (maskFP : ∀ S g, PSet S → FP g → FP (mask S g))
    (inside : ∀ S g m, S m → mask S g m = g m)
    (outside : ∀ S g m w, ¬ S m → V (mask S g m) w ≠ true)
    (tail : ∀ S n, PSet S → PSet (fun m => S m ∧ n < m))
    (zeroProgram : PartialComputable (fun _ => some 0)) :
    PCM V FP PSet h PartialComputable := by
  intro g hg S hs hi
  by_cases inf : InfiniteOn (fun m => S m ∧ ∃ w, V (g m) w = true)
  · have hmask : InfiniteOn (fun m => ∃ w, V (mask S g m) w = true) := by
      intro n
      obtain ⟨m,hm,hsm,w,hw⟩ := inf n
      exact ⟨m,hm,w,by rw [inside S g m hsm]; exact hw⟩
    obtain ⟨j,hj⟩ := io (mask S g) (maskFP S g hs hg) hmask
    apply Or.inl
    refine ⟨j,?_⟩
    intro n
    obtain ⟨m,hm,hvm⟩ := hj n
    have hS : S m := by
      by_cases hsm : S m
      · exact hsm
      · exact False.elim (outside S g m (h j m) hsm hvm)
    exact ⟨m,hm,hS,by rw [inside S g m hS] at hvm; exact hvm⟩
  · unfold InfiniteOn at inf
    obtain ⟨n,hn⟩ := Classical.not_forall.mp inf
    apply Or.inr
    refine ⟨fun m => S m ∧ n < m, fun _ => some 0, tail S n hs,?_,
      fun _ hm => hm.1,zeroProgram,?_⟩
    · intro k
      obtain ⟨m,hm,hsm⟩ := hi (max k n)
      exact ⟨m,by omega,hsm,by omega⟩
    · intro j hj
      obtain ⟨m,hsm,hvm⟩ := hj
      exact False.elim (hn ⟨m,hsm.2,hsm.1,h j m,hvm⟩)
end PCM

/-- Logical conditional independence bridge for two concrete model witnesses.
Truth in a standard model and falsity in a countermodel are actual premises,
as is the soundness implication for the indicated proof relation. -/
theorem two_model_unprovability
    (ProofPositive ProofNegative StandardTruth CountermodelTruth : Prop)
    (standardPositive : StandardTruth)
    (counterNegative : ¬ CountermodelTruth)
    (soundPositiveCounter : ProofPositive → CountermodelTruth)
    (soundNegativeStandard : ProofNegative → ¬ StandardTruth) :
    ¬ ProofPositive ∧ ¬ ProofNegative :=
  ⟨fun h => counterNegative (soundPositiveCounter h),
   fun h => (soundNegativeStandard h) standardPositive⟩


#print axioms emptyCNF_checks
#print axioms emptyMarkedCNF_checks
#print axioms emptyClause_semantic_reject
#print axioms cappedValue_eq
#print axioms capped_clock_iff
#print axioms Large.not_both
#print axioms Large.all_list
#print axioms compatible_no_both
#print axioms coverage_polarity
#print axioms lcc_gives_exact_polarities
#print axioms exact_polarities_give_lcc
#print axioms lcc_iff_exact_polarities
#print axioms firstVerdict_some_mem
#print axioms firstVerdict_exists_of_mem
#print axioms firstVerdict_correct
#print axioms positive_prefix
#print axioms negative_prefix
#print axioms lcc_finite_prefix
#print axioms reduction_preserves_witness
#print axioms reduction_preserves_negative
#print axioms firstValid_verifies
#print axioms finite_portfolio_obstruction
#print axioms finite_protected_disjunction_negative
#print axioms reduction_blocks_protected_extension
#print axioms nonreduction_excludes_specialized_acceptance
#print axioms strict_cone_of_no_least
#print axioms hard_portfolio_unbounded
#print axioms Large.finite_index
#print axioms blacklist_compatibility
#print axioms anchor_certificate_coverage
#print axioms record_onset
#print axioms initial_bound
#print axioms bounded_least
#print axioms unbounded_progress_records
#print axioms infinite_records_unbounded_after
#print axioms bounded_progress_finite_records
#print axioms ioUS_implies_pcm
#print axioms two_model_unprovability

end ATG.PaperII

namespace ATG.PaperII
/-! Executable raw parser and verifier, exactly on the six three-bit tokens.
The final singleton one is the physical terminal marker. -/
namespace RawParser
inductive State where
  | outside (clausesRev : CNF)
  | inside (clausesRev : CNF) (litsRev : List Literal)
  | name (clausesRev : CNF) (litsRev : List Literal) (positive : Bool) (strokes : Nat)
  deriving DecidableEq

def scan : Word → State → Option CNF
  | [true], .outside cs => some cs.reverse
  | false::false::false::tail, .outside cs => scan tail (.inside cs [])
  | false::false::true::tail, .inside cs ls => scan tail (.outside (ls.reverse::cs))
  | false::true::positive::tail, .inside cs ls => scan tail (.name cs ls (!positive) 0)
  | true::false::false::tail, .name cs ls p n => scan tail (.name cs ls p (n+1))
  | true::false::true::tail, .name cs ls p (n+1) =>
      scan tail (.inside cs (⟨n,p⟩::ls))
  | _, _ => none

theorem scan_strokes (k n : Nat) (rest : Word) (cs : CNF) (ls : List Literal) (p : Bool) :
    scan ((List.replicate k tokenStroke).flatten ++ rest) (.name cs ls p n) =
      scan rest (.name cs ls p (n+k)) := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
      rw [List.replicate_succ, List.flatten_cons, List.append_assoc]
      simp only [tokenStroke, List.cons_append, List.nil_append]
      change scan (true::false::false::((List.replicate k tokenStroke).flatten ++ rest)) _ = _
      rw [show scan (true::false::false::((List.replicate k tokenStroke).flatten ++ rest))
          (.name cs ls p n) =
        scan ((List.replicate k tokenStroke).flatten ++ rest) (.name cs ls p (n+1)) from rfl]
      rw [ih]
      congr 2
      omega

theorem scan_literal (l : Literal) (rest : Word) (cs : CNF) (ls : List Literal) :
    scan (encodeLiteral l ++ rest) (.inside cs ls) =
      scan rest (.inside cs (l::ls)) := by
  rcases l with ⟨n,p⟩
  cases p
  all_goals
    simp only [encodeLiteral, tokenPos, tokenNeg, Bool.false_eq_true,
      ↓reduceIte, List.cons_append, List.nil_append, List.append_assoc]
    rw [show scan _ (State.inside cs ls) = scan _ (State.name cs ls _ 0) from rfl]
    rw [scan_strokes, Nat.zero_add]
    rfl

theorem scan_literals (f : List Literal) (rest : Word) (cs : CNF) (ls : List Literal) :
    scan ((f.map encodeLiteral).flatten ++ rest) (.inside cs ls) =
      scan rest (.inside cs (f.reverse ++ ls)) := by
  induction f generalizing ls with
  | nil => simp
  | cons l f ih =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      rw [scan_literal, ih]
      simp

theorem scan_clause (f : List Literal) (rest : Word) (cs : CNF) :
    scan (encodeClause f ++ rest) (.outside cs) =
      scan rest (.outside (f::cs)) := by
  simp only [encodeClause, tokenOpen, List.cons_append, List.nil_append, List.append_assoc]
  rw [show scan _ (State.outside cs) = scan _ (State.inside cs []) from rfl]
  rw [scan_literals]
  simp only [List.append_nil]
  simp only [tokenClose, List.cons_append, List.nil_append]
  rw [show scan _ (State.inside cs f.reverse) =
    scan rest (.outside (f.reverse.reverse::cs)) from rfl]
  simp

theorem scan_clauses (f : CNF) (rest : Word) (cs : CNF) :
    scan ((f.map encodeClause).flatten ++ rest) (.outside cs) =
      scan rest (.outside (f.reverse ++ cs)) := by
  induction f generalizing cs with
  | nil => simp
  | cons c f ih =>
      simp only [List.map_cons, List.flatten_cons, List.append_assoc]
      rw [scan_clause, ih]
      simp

theorem scan_encoding (f : CNF) :
    scan (encodeCNF f) (.outside []) = some f := by
  rw [encodeCNF, scan_clauses]
  simp only [List.append_nil]
  change some f.reverse.reverse = some f
  simp

/-- A defensive exact round-trip check, itself executable on finite words. -/
def parse (w : Word) : Option CNF :=
  match scan w (.outside []) with
  | none => none
  | some f => if encodeCNF f = w then some f else none

theorem parse_sound {w : Word} {f : CNF} (h : parse w = some f) :
    encodeCNF f = w := by
  unfold parse at h
  split at h
  · contradiction
  · split at h
    · cases h
      assumption
    · contradiction

theorem parse_complete (f : CNF) : parse (encodeCNF f) = some f := by
  simp [parse,scan_encoding]

theorem parse_iff (w : Word) (f : CNF) :
    parse w = some f ↔ encodeCNF f = w :=
  ⟨parse_sound,fun h => h ▸ parse_complete f⟩

theorem formula_encoding_injective {f g : CNF} (h : encodeCNF f = encodeCNF g) :
    f = g := by
  have h1 := parse_complete f
  rw [h, parse_complete] at h1
  exact Option.some.inj h1.symm

def stripMarker (w : Word) : Option Word :=
  match w.reverse with
  | true::bits => some bits.reverse
  | _ => none

theorem stripMarker_iff (w bits : Word) :
    stripMarker w = some bits ↔ bits ++ [true] = w := by
  constructor
  · intro h
    unfold stripMarker at h
    split at h
    · rename_i xs hs
      cases h
      have hh := congrArg List.reverse hs
      simpa using hh.symm
    · contradiction
  · intro h
    rw [← h]
    simp [stripMarker]

def verify (w a : Word) : Bool :=
  match parse w, stripMarker a with
  | some f, some bits => semanticVerify f bits
  | _,_ => false

theorem verify_iff (w a : Word) :
    verify w a = true ↔ markedVerifierGraph w a := by
  constructor
  · intro h
    unfold verify at h
    split at h
    · rename_i f bits hf hb
      exact ⟨bits,(stripMarker_iff a bits).mp hb,f,parse_sound hf,h⟩
    · contradiction
  · rintro ⟨bits,hb,f,hf,hs⟩
    unfold verify
    rw [(parse_iff w f).mpr hf, (stripMarker_iff a bits).mpr hb]
    exact hs

#print axioms scan_strokes
#print axioms scan_literal
#print axioms scan_literals
#print axioms scan_clause
#print axioms scan_clauses
#print axioms scan_encoding
#print axioms parse_sound
#print axioms parse_complete
#print axioms parse_iff
#print axioms formula_encoding_injective
#print axioms stripMarker_iff
#print axioms verify_iff

end RawParser
end ATG.PaperII

namespace ATG.PaperII.RawParser

theorem stroke_length (n : Nat) :
    ((List.replicate n tokenStroke).flatten).length = 3*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.length_append, ih]
      simp [tokenStroke]
      omega

theorem literal_length (l : Literal) : (encodeLiteral l).length =
    3*(l.zeroBasedName+1)+6 := by
  rcases l with ⟨n,p⟩
  cases p <;> simp [encodeLiteral,tokenPos,tokenNeg,tokenEnd,tokenStroke] <;> omega

theorem clauseFold_bound (ls : List Literal) (k : Nat) :
    ls.foldl (fun m l => max m (l.zeroBasedName+1)) k ≤
      k + ((ls.map encodeLiteral).flatten).length := by
  induction ls generalizing k with
  | nil => simp
  | cons l ls ih =>
      simp only [List.foldl_cons, List.map_cons, List.flatten_cons, List.length_append]
      have hh := ih (max k (l.zeroBasedName+1))
      have hl := literal_length l
      omega

theorem clauseWidth_bound (ls : List Literal) :
    clauseWidth ls ≤ (encodeClause ls).length := by
  have h := clauseFold_bound ls 0
  simp [encodeClause,clauseWidth] at *
  omega

theorem formulaFold_bound (f : CNF) (k : Nat) :
    f.foldl (fun m c => max m (clauseWidth c)) k ≤
      k + ((f.map encodeClause).flatten).length := by
  induction f generalizing k with
  | nil => simp
  | cons c f ih =>
      simp only [List.foldl_cons,List.map_cons,List.flatten_cons,List.length_append]
      have h := ih (max k (clauseWidth c))
      have hc := clauseWidth_bound c
      omega

theorem formulaWidth_bound (f : CNF) : formulaWidth f + 1 ≤ (encodeCNF f).length := by
  have h := formulaFold_bound f 0
  simp [formulaWidth,encodeCNF] at *
  omega

/-- Every actual successful marked certificate is no longer than its marked input.
The raw assignment has exactly the greatest name's unary index. -/
theorem verifying_assignment_bound (w a : Word) (h : verify w a = true) :
    a.length ≤ w.length := by
  rcases (verify_iff w a).mp h with ⟨bits,hb,f,hf,hs⟩
  have hwidth := formulaWidth_bound f
  simp [semanticVerify] at hs
  rw [←hb,←hf]
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add]
  omega

#print axioms stroke_length
#print axioms literal_length
#print axioms clauseFold_bound
#print axioms clauseWidth_bound
#print axioms formulaFold_bound
#print axioms formulaWidth_bound
#print axioms verifying_assignment_bound

end ATG.PaperII.RawParser

namespace ATG.PaperII
namespace ClockRecord
/-- Polynomial-size actual rectangle of one-hot bits, with columns 0,...,τ.
Each value is computed by the exact capped recurrence, never full power. -/
def oneHot (τ v : Nat) : Word :=
  (List.range (τ+1)).map (fun k => k == v)
def rectangle (b τ d : Nat) : List Word :=
  (List.range (d+1)).map (fun j => oneHot τ (cappedValue b τ j))
def check (b τ d : Nat) (rows : List Word) : Bool :=
  (1 ≤ b) && (1 ≤ τ) && (1 ≤ d) &&
    (rows == rectangle b τ d) && (cappedValue b τ d == τ)

theorem oneHot_length (τ v : Nat) : (oneHot τ v).length = τ+1 := by
  simp [oneHot]

theorem rectangle_rows (b τ d : Nat) : (rectangle b τ d).length = d+1 := by
  simp [rectangle]

theorem rectangle_cells (b τ d : Nat) :
    (rectangle b τ d).flatten.length = (d+1)*(τ+1) := by
  simp [rectangle,List.length_flatten,Function.comp_def,oneHot_length]
  have h (l : List Nat) : (l.map (fun _ => τ+1)).sum = l.length*(τ+1) := by
    induction l with
    | nil => simp
    | cons x xs ih => simp [ih,Nat.add_mul,Nat.add_comm]
  simpa using h (List.range (d+1))

theorem cappedValue_le (b τ j : Nat) (hτ : 1 ≤ τ) :
    cappedValue b τ j ≤ τ := by
  cases j with
  | zero => exact hτ
  | succ j => exact Nat.min_le_left _ _

theorem oneHot_get (τ v k : Nat) (hk : k < τ+1) :
    (oneHot τ v)[k]? = some (k == v) := by
  simp [oneHot,hk]

theorem rectangle_bit (b τ d j k : Nat) (hj : j ≤ d) (hk : k ≤ τ) :
    ((rectangle b τ d)[j]?.bind (fun row => row[k]?)) =
      some (k == cappedValue b τ j) := by
  have hj' : j < d+1 := by omega
  have hk' : k < τ+1 := by omega
  simp [rectangle,hj',oneHot_get, hk']

theorem oneHot_injective {τ v v' : Nat} (hv : v ≤ τ)
    (h : oneHot τ v = oneHot τ v') : v = v' := by
  have hk : v < τ+1 := by omega
  have hh := congrArg (fun w : Word => w[v]?) h
  simpa [oneHot_get,hk] using hh

theorem clock_check_iff (b τ d : Nat) (rows : List Word) :
    check b τ d rows = true ↔ 1 ≤ b ∧ 1 ≤ τ ∧ 1 ≤ d ∧
      rows = rectangle b τ d ∧ τ ≤ b^d := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq]
  constructor
  · rintro ⟨⟨⟨⟨hb,hτ⟩,hd⟩,hr⟩,hv⟩
    exact ⟨hb,hτ,hd,hr,(capped_clock_iff b τ d hb hτ).mp hv⟩
  · rintro ⟨hb,hτ,hd,hr,hv⟩
    exact ⟨⟨⟨⟨hb,hτ⟩,hd⟩,hr⟩,(capped_clock_iff b τ d hb hτ).mpr hv⟩

theorem clock_record_exists_iff (b τ d : Nat) (hb : 1 ≤ b) (hτ : 1 ≤ τ)
    (hd : 1 ≤ d) :
    (∃ rows, check b τ d rows = true) ↔ τ ≤ b^d := by
  constructor
  · rintro ⟨rows,hr⟩
    exact ((clock_check_iff b τ d rows).mp hr).2.2.2.2
  · intro h
    exact ⟨rectangle b τ d,(clock_check_iff b τ d _).mpr ⟨hb,hτ,hd,rfl,h⟩⟩

#print axioms oneHot_length
#print axioms rectangle_rows
#print axioms rectangle_cells
#print axioms cappedValue_le
#print axioms oneHot_get
#print axioms rectangle_bit
#print axioms oneHot_injective
#print axioms clock_check_iff
#print axioms clock_record_exists_iff
end ClockRecord
end ATG.PaperII

namespace ATG.PaperII.ClockRecord
/-- Local cap recurrence at the supplied row indices. Values after d are unused. -/
def LocalValues (b τ d : Nat) (v : Nat → Nat) : Prop :=
  v 0 = 1 ∧ (∀ i < d, v (i+1) = min τ (b*v i)) ∧ v d = τ

theorem localValues_unique {b τ d : Nat} {v : Nat → Nat}
    (h : LocalValues b τ d v) : ∀ j ≤ d, v j = cappedValue b τ j := by
  intro j
  induction j with
  | zero => intro _; exact h.1
  | succ j ih =>
      intro hj
      rw [h.2.1 j (by omega),ih (by omega)]
      rfl

/-- Local row predicate is equivalent to actual capped record equality.
No power is needed to build or test the one-hot rows. -/
theorem clock_local_iff (b τ d : Nat) (rows : List Word) :
    check b τ d rows = true ↔
      1 ≤ b ∧ 1 ≤ τ ∧ 1 ≤ d ∧
      ∃ v : Nat → Nat, LocalValues b τ d v ∧
        rows = (List.range (d+1)).map (fun j => oneHot τ (v j)) := by
  constructor
  · intro h
    rcases (clock_check_iff b τ d rows).mp h with ⟨hb,hτ,hd,hr,hc⟩
    exact ⟨hb,hτ,hd,cappedValue b τ,⟨rfl,fun _ _ => rfl,
      (capped_clock_iff b τ d hb hτ).mpr hc⟩,hr⟩
  · rintro ⟨hb,hτ,hd,v,hv,hr⟩
    have hlast : cappedValue b τ d = τ :=
      (localValues_unique hv d (Nat.le_refl _)).symm.trans hv.2.2
    have hrow : rows = rectangle b τ d := by
      rw [hr,rectangle]
      apply List.map_congr_left
      intro j hj
      rw [localValues_unique hv j (by have := List.mem_range.mp hj; omega)]
    exact (clock_check_iff b τ d rows).mpr ⟨hb,hτ,hd,hrow,
      (capped_clock_iff b τ d hb hτ).mp hlast⟩

#print axioms localValues_unique
#print axioms clock_local_iff
end ATG.PaperII.ClockRecord

namespace ATG.PaperII.RawParser
/-! Raw concatenation pair 1^|F|0Fa with a single physical marker. -/
def pairEncode (F a : Word) : Word :=
  List.replicate F.length true ++ [false] ++ F ++ a ++ [true]
def readUnaryHeader : Word → Option (Nat × Word)
  | [] => none
  | false :: rest => some (0,rest)
  | true :: rest => (readUnaryHeader rest).map (fun (n,w) => (n+1,w))
def readPair (w : Word) : Option (Word × Word) :=
  match stripMarker w with
  | none => none
  | some raw =>
    match readUnaryHeader raw with
    | none => none
    | some (n,tail) =>
      if n ≤ tail.length then some (tail.take n,tail.drop n) else none

theorem readUnaryHeader_iff (w : Word) (n : Nat) (rest : Word) :
    readUnaryHeader w = some (n,rest) ↔
      w = List.replicate n true ++ [false] ++ rest := by
  induction w generalizing n with
  | nil => cases n <;> simp [readUnaryHeader,List.replicate_succ]
  | cons b w ih =>
      cases b
      · cases n <;> simp [readUnaryHeader,List.replicate_succ]
      · cases n with
        | zero =>
          constructor
          · intro h
            unfold readUnaryHeader at h
            cases hh : readUnaryHeader w <;> simp [hh] at h
          · simp
        | succ n =>
          simp [readUnaryHeader,List.replicate_succ]
          constructor
          · intro h
            cases hh : readUnaryHeader w with
            | none => simp [hh] at h
            | some z =>
                rcases z with ⟨k,r⟩
                simp [hh] at h
                rcases h with ⟨hk,hr⟩
                subst k
                subst r
                simpa using (ih n).mp hh
          · intro h
            rw [(ih n).mpr (by simpa using h)]

theorem readPair_complete (F a : Word) :
    readPair (pairEncode F a) = some (F,a) := by
  unfold readPair pairEncode
  rw [(stripMarker_iff _ _).mpr rfl]
  change (match readUnaryHeader _ with | none => none | some (n,tail) => if n ≤ tail.length then some (tail.take n,tail.drop n) else none) = _
  rw [(readUnaryHeader_iff _ F.length (F++a)).mpr (by simp [List.append_assoc])]
  simp

theorem readPair_sound {w F a : Word} (h : readPair w = some (F,a)) :
    pairEncode F a = w := by
  unfold readPair at h
  cases hs : stripMarker w with
  | none => simp [hs] at h
  | some raw =>
      rw [hs] at h
      change (match readUnaryHeader raw with | none => none | some (n,tail) => if n ≤ tail.length then some (tail.take n,tail.drop n) else none) = _ at h
      cases hu : readUnaryHeader raw with
      | none => simp [hu] at h
      | some z =>
          rcases z with ⟨n,tail⟩
          rw [hu] at h
          change (if n ≤ tail.length then some (tail.take n,tail.drop n) else none) = _ at h
          split at h
          · rename_i hlen
            have hEq := Option.some.inj h
            have hf : tail.take n = F := congrArg Prod.fst hEq
            have ha : tail.drop n = a := congrArg Prod.snd hEq
            have hl : F.length = n := by rw [←hf,List.length_take,Nat.min_eq_left hlen]
            have hta : tail = F ++ a := by
              rw [←hf,←ha,List.take_append_drop]
            have hr := (readUnaryHeader_iff raw n tail).mp hu
            rw [(stripMarker_iff w raw).mp hs |>.symm,hr,hta]
            simp [pairEncode,hl,List.append_assoc]
          · contradiction

theorem readPair_iff (w F a : Word) :
    readPair w = some (F,a) ↔ pairEncode F a = w :=
  ⟨readPair_sound,fun h => h ▸ readPair_complete F a⟩

def goodPair (w : Word) : Bool :=
  match readPair w with
  | some (F,a) => verify (F ++ [true]) (a ++ [true])
  | none => false

theorem goodPair_iff (w : Word) : goodPair w = true ↔
    ∃ F a, pairEncode F a = w ∧ markedVerifierGraph (F++[true]) (a++[true]) := by
  constructor
  · intro h
    unfold goodPair at h
    split at h
    · rename_i F a he
      exact ⟨F,a,readPair_sound he,(verify_iff _ _).mp h⟩
    · contradiction
  · rintro ⟨F,a,hp,hv⟩
    rw [←hp,goodPair,readPair_complete]
    exact (verify_iff _ _).mpr hv

#print axioms readUnaryHeader_iff
#print axioms readPair_complete
#print axioms readPair_sound
#print axioms readPair_iff
#print axioms goodPair_iff
end ATG.PaperII.RawParser

namespace ATG.PaperII
namespace Selector
/-! Actual two-branch CNF disjunction, using one fresh unary variable.
A final selector tautology fixes the width even for empty conjunctions. -/
def idx (f g : CNF) : Nat := max (formulaWidth f) (formulaWidth g)
def sel (f g : CNF) (b : Bool) : Literal := ⟨idx f g,b⟩
def disj (f g : CNF) : CNF :=
  f.map (fun c => sel f g true :: c) ++
  g.map (fun c => sel f g false :: c) ++
  [[sel f g true,sel f g false]]

theorem foldMax_ge_init {α : Type} (v : α → Nat) (l : List α) (k : Nat) :
    k ≤ l.foldl (fun m a => max m (v a)) k := by
  induction l generalizing k with
  | nil => exact Nat.le_refl _
  | cons a l ih => exact Nat.le_trans (Nat.le_max_left _ _) (ih _)

theorem foldMax_ge_mem {α : Type} (v : α → Nat) (l : List α) (k : Nat)
    {a : α} (ha : a ∈ l) : v a ≤ l.foldl (fun m x => max m (v x)) k := by
  induction l generalizing k with
  | nil => simp at ha
  | cons b l ih =>
      rcases List.mem_cons.mp ha with rfl | hm
      · exact Nat.le_trans (Nat.le_max_right _ _) (foldMax_ge_init v l _)
      · exact ih _ hm

theorem foldMax_le {α : Type} (v : α → Nat) (l : List α) (k N : Nat)
    (hk : k ≤ N) (h : ∀ a ∈ l, v a ≤ N) :
    l.foldl (fun m a => max m (v a)) k ≤ N := by
  induction l generalizing k with
  | nil => exact hk
  | cons a l ih =>
      exact ih _ (Nat.max_le.mpr ⟨hk,h a (by simp)⟩)
        (fun b hb => h b (by simp [hb]))

theorem literal_lt_width {f : CNF} {c : List Literal} {l : Literal}
    (hc : c ∈ f) (hl : l ∈ c) : l.zeroBasedName < formulaWidth f := by
  have h1 : l.zeroBasedName+1 ≤ clauseWidth c :=
    foldMax_ge_mem (fun l : Literal => l.zeroBasedName+1) c 0 hl
  have h2 : clauseWidth c ≤ formulaWidth f := foldMax_ge_mem clauseWidth f 0 hc
  omega

theorem width_le {f : CNF} {N : Nat}
    (h : ∀ c ∈ f, ∀ l ∈ c, l.zeroBasedName+1 ≤ N) : formulaWidth f ≤ N := by
  apply foldMax_le clauseWidth f 0 N (Nat.zero_le _)
  intro c hc
  exact foldMax_le (fun l : Literal => l.zeroBasedName+1) c 0 N (Nat.zero_le _)
    (fun l hl => h c hc l hl)

theorem width_disj (f g : CNF) : formulaWidth (disj f g) = idx f g + 1 := by
  apply Nat.le_antisymm
  · apply width_le
    intro c hc l hl
    simp only [disj,List.mem_append,List.mem_singleton,List.mem_map] at hc
    rcases hc with (⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩) | rfl
    · rcases List.mem_cons.mp hl with rfl | hm
      · exact Nat.le_refl _
      · have h := literal_lt_width hc hm
        have hh : formulaWidth f ≤ idx f g := Nat.le_max_left _ _
        omega
    · rcases List.mem_cons.mp hl with rfl | hm
      · exact Nat.le_refl _
      · have h := literal_lt_width hc hm
        have hh : formulaWidth g ≤ idx f g := Nat.le_max_right _ _
        omega
    · simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
      rcases hl with rfl | rfl <;> exact Nat.le_refl _
  · have hc : [sel f g true,sel f g false] ∈ disj f g := by simp [disj]
    have h := literal_lt_width hc (show sel f g true ∈ [sel f g true,sel f g false] by simp)
    exact h

def bodyTrue (f : CNF) (a : Word) : Prop :=
  ∀ c ∈ f, ∃ l ∈ c, litTrue a l = true

theorem semantic_iff (f : CNF) (a : Word) :
    semanticVerify f a = true ↔ a.length = formulaWidth f ∧ bodyTrue f a := by
  simp [semanticVerify,bodyTrue,List.all_eq_true,List.any_eq_true]

theorem lit_take {a : Word} {l : Literal} {N : Nat} (h : l.zeroBasedName < N) :
    litTrue (a.take N) l = litTrue a l := by
  simp [litTrue,h]

theorem body_take (f : CNF) (a : Word) :
    bodyTrue f a → bodyTrue f (a.take (formulaWidth f)) := by
  intro h c hc
  rcases h c hc with ⟨l,hl,ht⟩
  exact ⟨l,hl,(lit_take (literal_lt_width hc hl)).trans ht⟩

theorem restrict_verifies (f : CNF) (a : Word) (h : formulaWidth f ≤ a.length)
    (ht : bodyTrue f a) : semanticVerify f (a.take (formulaWidth f)) = true :=
  (semantic_iff _ _).mpr ⟨by simp [List.length_take,Nat.min_eq_left h],body_take _ _ ht⟩

theorem absent_selector_left (f g : CNF) (a : Word)
    (h : bodyTrue (disj f g) a) (hs : litTrue a (sel f g true) = false) :
    bodyTrue f a := by
  intro c hc
  have hh : sel f g true :: c ∈ disj f g := by simp [disj,hc]
  rcases h _ hh with ⟨l,hl,ht⟩
  rcases List.mem_cons.mp hl with rfl | hm
  · rw [hs] at ht
    contradiction
  · exact ⟨l,hm,ht⟩

theorem absent_selector_right (f g : CNF) (a : Word)
    (h : bodyTrue (disj f g) a) (hs : litTrue a (sel f g false) = false) :
    bodyTrue g a := by
  intro c hc
  have hh : sel f g false :: c ∈ disj f g := by simp [disj,hc]
  rcases h _ hh with ⟨l,hl,ht⟩
  rcases List.mem_cons.mp hl with rfl | hm
  · rw [hs] at ht
    contradiction
  · exact ⟨l,hm,ht⟩

theorem disj_extract (f g : CNF) (a : Word) (h : semanticVerify (disj f g) a = true) :
    semanticVerify f (a.take (formulaWidth f)) = true ∨
    semanticVerify g (a.take (formulaWidth g)) = true := by
  rcases (semantic_iff _ _).mp h with ⟨hlen,hbody⟩
  rw [width_disj] at hlen
  have hf : formulaWidth f ≤ idx f g := Nat.le_max_left _ _
  have hg : formulaWidth g ≤ idx f g := Nat.le_max_right _ _
  have hpos : idx f g < a.length := by omega
  cases hb : a[idx f g] <;>
    have hb' := List.getElem?_eq_getElem hpos (l:=a)
  · left
    apply restrict_verifies f a (by omega)
    apply absent_selector_left f g a hbody
    simp [litTrue,sel,hb',hb]
  · right
    apply restrict_verifies g a (by omega)
    apply absent_selector_right f g a hbody
    simp [litTrue,sel,hb',hb]

/-- Pad a branch witness to the common index and append the chosen selector. -/
def inject (a : Word) (N : Nat) (b : Bool) : Word :=
  a ++ List.replicate (N-a.length) false ++ [b]

theorem inject_length (a : Word) (N : Nat) (b : Bool) (h : a.length ≤ N) :
    (inject a N b).length = N+1 := by simp [inject]; omega

theorem inject_bit (a : Word) (N : Nat) (b : Bool) (h : a.length ≤ N) :
    (inject a N b)[N]? = some b := by
  unfold inject
  have hlen : (a ++ List.replicate (N-a.length) false).length = N := by simp; omega
  rw [List.getElem?_append_right (by omega),hlen]
  simp

theorem inject_lit (a : Word) (N : Nat) (b : Bool) (l : Literal)
    (h : l.zeroBasedName < a.length) : litTrue (inject a N b) l = litTrue a l := by
  simp only [inject,List.append_assoc,litTrue]
  rw [List.getElem?_append_left h]

theorem inject_body (f : CNF) (a : Word) (N : Nat) (b : Bool)
    (h : semanticVerify f a = true) : bodyTrue f (inject a N b) := by
  rcases (semantic_iff _ _).mp h with ⟨hl,hb⟩
  intro c hc
  rcases hb c hc with ⟨l,hm,ht⟩
  exact ⟨l,hm,(inject_lit a N b l (by rw [hl]; exact literal_lt_width hc hm)).trans ht⟩

theorem disj_inject_left (f g : CNF) (a : Word) (h : semanticVerify f a = true) :
    semanticVerify (disj f g) (inject a (idx f g) false) = true := by
  have hl := ((semantic_iff _ _).mp h).1
  have hb : a.length ≤ idx f g := by rw [hl]; exact Nat.le_max_left _ _
  have hbit := inject_bit a (idx f g) false hb
  apply (semantic_iff _ _).mpr
  constructor
  · rw [inject_length _ _ _ hb,width_disj]
  · intro c hc
    simp only [disj,List.mem_append,List.mem_singleton,List.mem_map] at hc
    rcases hc with (⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩) | rfl
    · rcases inject_body f a (idx f g) false h c hc with ⟨l,hm,ht⟩
      exact ⟨l,List.mem_cons_of_mem _ hm,ht⟩
    · exact ⟨sel f g false,by simp,by simp [litTrue,sel,hbit]⟩
    · exact ⟨sel f g false,by simp,by simp [litTrue,sel,hbit]⟩

theorem disj_inject_right (f g : CNF) (a : Word) (h : semanticVerify g a = true) :
    semanticVerify (disj f g) (inject a (idx f g) true) = true := by
  have hl := ((semantic_iff _ _).mp h).1
  have hb : a.length ≤ idx f g := by rw [hl]; exact Nat.le_max_right _ _
  have hbit := inject_bit a (idx f g) true hb
  apply (semantic_iff _ _).mpr
  constructor
  · rw [inject_length _ _ _ hb,width_disj]
  · intro c hc
    simp only [disj,List.mem_append,List.mem_singleton,List.mem_map] at hc
    rcases hc with (⟨c,hc,rfl⟩ | ⟨c,hc,rfl⟩) | rfl
    · exact ⟨sel f g true,by simp,by simp [litTrue,sel,hbit]⟩
    · rcases inject_body g a (idx f g) true h c hc with ⟨l,hm,ht⟩
      exact ⟨l,List.mem_cons_of_mem _ hm,ht⟩
    · exact ⟨sel f g true,by simp,by simp [litTrue,sel,hbit]⟩

#print axioms foldMax_ge_init
#print axioms foldMax_ge_mem
#print axioms foldMax_le
#print axioms literal_lt_width
#print axioms width_le
#print axioms width_disj
#print axioms semantic_iff
#print axioms lit_take
#print axioms body_take
#print axioms restrict_verifies
#print axioms absent_selector_left
#print axioms absent_selector_right
#print axioms disj_extract
#print axioms inject_length
#print axioms inject_bit
#print axioms inject_lit
#print axioms inject_body
#print axioms disj_inject_left
#print axioms disj_inject_right
end Selector
end ATG.PaperII

namespace ATG.PaperII.Selector
def rawLength (f : CNF) : Nat := ((f.map encodeClause).flatten).length

theorem encode_length (f : CNF) : (encodeCNF f).length = rawLength f + 1 := by
  simp [encodeCNF,rawLength]

theorem clause_count_bound (f : CNF) : f.length ≤ rawLength f := by
  induction f with
  | nil => simp [rawLength]
  | cons c f ih =>
      have h : 1 ≤ (encodeClause c).length := by
        simp [encodeClause,tokenOpen,tokenClose]
      simp only [rawLength,List.map_cons,List.flatten_cons,List.length_append,List.length_cons] at *
      omega

theorem rawLength_append (f g : CNF) :
    rawLength (f++g) = rawLength f + rawLength g := by
  simp [rawLength]

theorem prepend_clause_length (s : Literal) (c : List Literal) :
    (encodeClause (s::c)).length = (encodeClause c).length + (encodeLiteral s).length := by
  simp [encodeClause]; omega

theorem guarded_length (f : CNF) (s : Literal) :
    rawLength (f.map (fun c => s::c)) = rawLength f + f.length * (encodeLiteral s).length := by
  induction f with
  | nil => simp [rawLength]
  | cons c f ih =>
      simp only [rawLength,List.map_cons,List.flatten_cons,List.length_append,List.length_cons] at *
      rw [prepend_clause_length,ih,Nat.add_mul]
      omega

theorem disj_exact_length (f g : CNF) :
    (encodeCNF (disj f g)).length =
      rawLength f + rawLength g +
      (f.length+g.length+2)*(3*(idx f g+1)+6) + 7 := by
  rw [encode_length,disj,rawLength_append,rawLength_append,
    guarded_length,guarded_length,
    RawParser.literal_length,RawParser.literal_length]
  simp only [sel]
  have h : rawLength [[sel f g true, sel f g false]] =
      2*(3*(idx f g+1)+6)+6 := by
    simp [rawLength,encodeClause,tokenOpen,tokenClose,RawParser.literal_length,sel]
    omega
  simp only [sel] at h
  rw [h]
  simp only [Nat.add_mul]
  omega

/-- Native output is quadratically bounded in combined physical input length.
This is an explicit word-size bound, not a claimed native TM elapsed clock. -/
theorem disj_polynomial_size (f g : CNF) :
    let M := (encodeCNF f).length + (encodeCNF g).length
    (encodeCNF (disj f g)).length ≤ M + (M+2)*(3*(M+1)+6)+7 := by
  dsimp
  let M := (encodeCNF f).length + (encodeCNF g).length
  have hf := encode_length f
  have hg := encode_length g
  have hfc := clause_count_bound f
  have hgc := clause_count_bound g
  have hfw := RawParser.formulaWidth_bound f
  have hgw := RawParser.formulaWidth_bound g
  have hr : rawLength f + rawLength g ≤ M := by dsimp [M]; omega
  have hc : f.length + g.length + 2 ≤ M+2 := by dsimp [M]; omega
  have hi : idx f g ≤ M := by dsimp [idx,M]; omega
  have hm : 3*(idx f g+1)+6 ≤ 3*(M+1)+6 := by omega
  have hp := Nat.mul_le_mul hc hm
  rw [disj_exact_length]
  change _ ≤ M+(M+2)*(3*(M+1)+6)+7
  omega

theorem marked_exact (f : CNF) (a : Word) :
    RawParser.verify (encodeCNF f) (a++[true]) = semanticVerify f a := by
  simp [RawParser.verify,RawParser.parse_complete,
    (RawParser.stripMarker_iff _ _).mpr rfl]

theorem marked_disj_extract (f g : CNF) (a : Word)
    (h : RawParser.verify (encodeCNF (disj f g)) (a++[true]) = true) :
    RawParser.verify (encodeCNF f) (a.take (formulaWidth f) ++ [true]) = true ∨
    RawParser.verify (encodeCNF g) (a.take (formulaWidth g) ++ [true]) = true := by
  simp only [marked_exact] at *
  exact disj_extract f g a h

theorem marked_disj_inject_left (f g : CNF) (a : Word)
    (h : RawParser.verify (encodeCNF f) (a++[true]) = true) :
    RawParser.verify (encodeCNF (disj f g)) (inject a (idx f g) false ++ [true]) = true := by
  simp only [marked_exact] at *
  exact disj_inject_left f g a h

theorem marked_disj_inject_right (f g : CNF) (a : Word)
    (h : RawParser.verify (encodeCNF g) (a++[true]) = true) :
    RawParser.verify (encodeCNF (disj f g)) (inject a (idx f g) true ++ [true]) = true := by
  simp only [marked_exact] at *
  exact disj_inject_right f g a h

theorem disj_sat_iff (f g : CNF) :
    (∃ a, semanticVerify (disj f g) a = true) ↔
      (∃ a, semanticVerify f a = true) ∨ (∃ a, semanticVerify g a = true) := by
  constructor
  · rintro ⟨a,h⟩
    rcases disj_extract f g a h with h | h
    · exact Or.inl ⟨_,h⟩
    · exact Or.inr ⟨_,h⟩
  · rintro (⟨a,h⟩ | ⟨a,h⟩)
    · exact ⟨_,disj_inject_left f g a h⟩
    · exact ⟨_,disj_inject_right f g a h⟩

#print axioms encode_length
#print axioms clause_count_bound
#print axioms rawLength_append
#print axioms prepend_clause_length
#print axioms guarded_length
#print axioms disj_exact_length
#print axioms disj_polynomial_size
#print axioms marked_exact
#print axioms marked_disj_extract
#print axioms marked_disj_inject_left
#print axioms marked_disj_inject_right
#print axioms disj_sat_iff
end ATG.PaperII.Selector

namespace ATG.PaperII.Selector
/-! Finite-family actual folds. Membership branch may be selected by
the returned index; no ambient SAT search. -/
def family : List CNF → CNF
  | [] => [[]]
  | f::fs => disj f (family fs)

def project : List CNF → Word → Option (Nat × Word)
  | [],_ => none
  | f::fs,a =>
    let w := a.take (formulaWidth f)
    if semanticVerify f w then some (0,w)
    else (project fs (a.take (formulaWidth (family fs)))).map (fun (j,b) => (j+1,b))

theorem family_project (fs : List CNF) (a : Word)
    (h : semanticVerify (family fs) a = true) :
    ∃ j f b, project fs a = some (j,b) ∧ fs[j]? = some f ∧ semanticVerify f b = true := by
  induction fs generalizing a with
  | nil => simp [family,emptyClause_semantic_reject] at h
  | cons f fs ih =>
      have hh := disj_extract f (family fs) a h
      by_cases hp : semanticVerify f (a.take (formulaWidth f)) = true
      · exact ⟨0,f,a.take (formulaWidth f),by simp [project,hp],rfl,hp⟩
      · have hn : semanticVerify f (a.take (formulaWidth f)) = false := by
          cases h : semanticVerify f (a.take (formulaWidth f)) <;> simp_all
        have ht : semanticVerify (family fs) (a.take (formulaWidth (family fs))) = true := by
          rcases hh with hh | hh
          · contradiction
          · exact hh
        rcases ih _ ht with ⟨j,g,b,hp,hg,hb⟩
        exact ⟨j+1,g,b,by simp [project,hn,hp],hg,hb⟩

/-- Embed a specified witness through an explicit sequence of selectors. -/
def familyInject : List CNF → Nat → Word → Word
  | [],_,a => a
  | f::fs,0,a => inject a (idx f (family fs)) false
  | f::fs,j+1,a => inject (familyInject fs j a) (idx f (family fs)) true

theorem family_inject (fs : List CNF) (j : Nat) (f : CNF) (a : Word)
    (hf : fs[j]? = some f) (ha : semanticVerify f a = true) :
    semanticVerify (family fs) (familyInject fs j a) = true := by
  induction fs generalizing j with
  | nil => simp at hf
  | cons g gs ih =>
      cases j with
      | zero =>
        have hgf : g = f := Option.some.inj hf
        subst g
        exact disj_inject_left f (family gs) a ha
      | succ j => exact disj_inject_right g (family gs) _ (ih j hf)

theorem family_sat_iff (fs : List CNF) :
    (∃ a, semanticVerify (family fs) a = true) ↔
      ∃ (j : Nat) (f : CNF) (a : Word), fs[j]? = some f ∧ semanticVerify f a = true := by
  constructor
  · rintro ⟨a,h⟩
    rcases family_project fs a h with ⟨j,f,b,_,hf,hv⟩
    exact ⟨j,f,b,hf,hv⟩
  · rintro ⟨j,f,a,hf,hv⟩
    exact ⟨familyInject fs j a,family_inject fs j f a hf hv⟩

#print axioms family_project
#print axioms family_inject
#print axioms family_sat_iff
end ATG.PaperII.Selector

namespace ATG.PaperII.Selector
/-- Combined marked input length, with one unit per component for list overhead. -/
def budget : List CNF → Nat
  | [] => 0
  | f::fs => (encodeCNF f).length + budget fs

theorem family_width (fs : List CNF) : formulaWidth (family fs) ≤ budget fs := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
      rw [family,width_disj,budget]
      have hf := RawParser.formulaWidth_bound f
      have ht := encode_length f
      have h0 : 1 ≤ (encodeCNF f).length := by omega
      simp [idx]
      omega

theorem family_clause_count (fs : List CNF) : (family fs).length ≤ budget fs+1 := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
      simp [family,disj,budget]
      have hf := clause_count_bound f
      have he := encode_length f
      omega

theorem family_length_count (fs : List CNF) : fs.length ≤ budget fs := by
  induction fs with
  | nil => decide
  | cons f fs ih =>
      simp [budget]
      have hf := encode_length f
      omega

theorem rawLength_disj (f g : CNF) :
    rawLength (disj f g) =
      rawLength f + rawLength g +
      (f.length+g.length+2)*(3*(idx f g+1)+6)+6 := by
  have h := disj_exact_length f g
  rw [encode_length] at h
  omega

/-- Uniform polynomial literal-size bound for an arbitrary finite list,
not only a fixed finite external portfolio. -/
theorem family_resource (fs : List CNF) (B : Nat) (hB : budget fs ≤ B) :
    rawLength (family fs) ≤ budget fs + 6 +
      fs.length*((B+3)*(3*(B+1)+6)+6) := by
  induction fs with
  | nil => simp [family,budget,rawLength,encodeClause,tokenOpen,tokenClose]
  | cons f fs ih =>
      have hft : (encodeCNF f).length + budget fs ≤ B := hB
      have hTail := ih (by omega)
      have hfw := RawParser.formulaWidth_bound f
      have htw := family_width fs
      have hfc := clause_count_bound f
      have htc := family_clause_count fs
      have he := encode_length f
      have hidx : idx f (family fs) ≤ B := by
        simp only [idx]
        omega
      have hcount : f.length + (family fs).length + 2 ≤ B+3 := by omega
      have hMul := Nat.mul_le_mul hcount
        (show 3*(idx f (family fs)+1)+6 ≤ 3*(B+1)+6 by omega)
      rw [family,rawLength_disj,budget,List.length_cons,Nat.add_mul fs.length 1, Nat.one_mul]
      omega

theorem family_polynomial_size (fs : List CNF) :
    (encodeCNF (family fs)).length ≤ budget fs+7+
      budget fs*((budget fs+3)*(3*(budget fs+1)+6)+6) := by
  have h := family_resource fs (budget fs) (Nat.le_refl _)
  have hMul := Nat.mul_le_mul_right ((budget fs+3)*(3*(budget fs+1)+6)+6)
    (family_length_count fs)
  rw [encode_length]
  omega

#print axioms family_width
#print axioms family_clause_count
#print axioms family_length_count
#print axioms rawLength_disj
#print axioms family_resource
#print axioms family_polynomial_size
end ATG.PaperII.Selector
