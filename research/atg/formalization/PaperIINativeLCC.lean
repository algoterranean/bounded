import PaperI
import PaperII

/-! Concrete clocked native subroutine evaluator for the fair-list LCC
construction. The candidate stage executes actual finite search/decision
tables and returns only outputs/verdicts from genuine native histories.
The interpreter is not yet compiled to a single 972-row controller table. -/
namespace ATG.PaperII.NativeLCC
open PaperI.Native

abbrev Word := ATG.PaperII.Word

structure Routine where
  code : Word
  degree : Nat
  deriving DecidableEq

def ticks (r : Routine) (x : Word) : Nat := (x.length+2)^r.degree

def rows (k : Kind) (r : Routine) (x : Word) : List Config :=
  let M := parseMarked k r.code
  let T := ticks r x
  makeChain (step k M x) (initial k M T) T

def lastRow (k : Kind) (r : Routine) (x : Word) : Config :=
  let M := parseMarked k r.code
  (rows k r x).getD (ticks r x) (initial k M (ticks r x))

theorem rows_check (k : Kind) (r : Routine) (x : Word) :
    checkRows k (parseMarked k r.code) x (ticks r x) (rows k r x) = true := by
  apply (checkRows_exact _ _ _ _ _).mpr
  exact ⟨makeChain_length _ _ _,makeChain_head _ _ _,makeChain_valid _ _ _⟩

theorem rows_length (k : Kind) (r : Routine) (x : Word) :
    (rows k r x).length = ticks r x + 1 :=
  ((checkRows_exact _ _ _ _ _).mp (rows_check k r x)).1

theorem last_output_bound (k : Kind) (r : Routine) (x : Word) :
    (lastRow k r x).output.length ≤ ticks r x := by
  exact (checked_trace_inv rfl (rows_check k r x) _ (Nat.le_refl _)).2.2.2.2.2.2

/-- The accepted native search output, including the true final appended
bit. Timeout, malformed table and NO do not yield an output witness. -/
def search (r : Routine) (x : Word) : Option Word :=
  match parseMarked .search r.code with
  | none => none
  | some C =>
    let c := lastRow .search r x
    if c.state = C.q then some c.output else none

def decision (r : Routine) (x : Word) : Option Bool :=
  match parseMarked .decision r.code with
  | none => none
  | some C =>
    let c := lastRow .decision r x
    if c.state = C.q then some true
    else if c.state = C.q+1 then some false else none

theorem search_exact (r : Routine) (x w : Word) :
    search r x = some w ↔ ∃ C,
      parseMarked .search r.code = some C ∧
      (lastRow .search r x).state=C.q ∧
      (lastRow .search r x).output=w := by
  unfold search
  cases parseMarked .search r.code <;> simp

theorem search_size (r : Routine) (x w : Word) (h : search r x = some w) :
    w.length ≤ ticks r x := by
  rcases (search_exact _ _ _).mp h with ⟨_,_,_,hw⟩
  rw [←hw]
  exact last_output_bound _ _ _

theorem decision_yes_exact (r : Routine) (x : Word) :
    decision r x = some true ↔ ∃ C, parseMarked .decision r.code = some C ∧
      (lastRow .decision r x).state=C.q := by
  unfold decision
  cases parseMarked .decision r.code <;> simp

theorem decision_no_exact (r : Routine) (x : Word) :
    decision r x = some false ↔ ∃ C, parseMarked .decision r.code = some C ∧
      (lastRow .decision r x).state=C.q+1 := by
  unfold decision
  cases parseMarked .decision r.code <;> simp
  rename_i C
  split
  · rename_i he
    simp [he]
  · simp_all

/-- Exact actual packed native trace is associated to a successful search,
and its word length has the earlier concrete quadratic trace ceiling. -/
theorem search_trace (r : Routine) (x w : Word) (h : search r x = some w) :
    ∃ C z, parseMarked .search r.code = some C ∧
      (lastRow .search r x).state=C.q ∧ (lastRow .search r x).output=w ∧
      checkPackedTrace .search r.code (mark x) (ticks r x) z=true ∧
      z.length≤21*(r.code.length+(mark x).length+ticks r x+4)^2 := by
  rcases (search_exact _ _ _).mp h with ⟨C,hp,hs,hw⟩
  have hr : checkRows .search (some C) x (ticks r x) (rows .search r x) = true := by
    rw [←hp]
    exact rows_check _ _ _
  have hz := checked_packed_roundtrip_valid hp hr
  exact ⟨C,_,hp,hs,hw,hz,checked_packed_length_bound hz⟩

theorem decision_yes_trace (r : Routine) (x : Word) (h : decision r x = some true) :
    ∃ C z, parseMarked .decision r.code = some C ∧
      (lastRow .decision r x).state=C.q ∧
      checkPackedTrace .decision r.code (mark x) (ticks r x) z=true ∧
      z.length≤21*(r.code.length+(mark x).length+ticks r x+4)^2 := by
  rcases (decision_yes_exact _ _).mp h with ⟨C,hp,hs⟩
  have hr : checkRows .decision (some C) x (ticks r x) (rows .decision r x) = true := by
    rw [←hp]
    exact rows_check _ _ _
  have hz := checked_packed_roundtrip_valid hp hr
  exact ⟨C,_,hp,hs,hz,checked_packed_length_bound hz⟩

/-- Literal raw triple for the negative checker. No nested marked words
are smuggled into a raw SAT witness. -/
def pair (a b : Word) : Word := List.replicate a.length true ++ [false] ++ a ++ b
def triple (p F c : Word) : Word := pair p (pair F c)
theorem pair_length (a b : Word) : (pair a b).length = 2*a.length+b.length+1 := by
  simp [pair]; omega
theorem triple_length (p F c : Word) :
    (triple p F c).length = 2*p.length+2*F.length+c.length+2 := by
  rw [triple,pair_length,pair_length]; omega

structure Entry where
  generator : Routine
  certificate : Routine
  deriving DecidableEq

def checkR (R : Routine) (p F c : Word) : Bool :=
  decision R (triple p F c) == some true

/-- Genuine candidate stage. Only when the generated raw key equals the
queried key are native certificate computations consulted. -/
def candidate (R : Routine) (e : Entry) (x p F : Word) : Option Bool :=
  match search e.generator x with
  | none => none
  | some key =>
    if key=F then
      match search e.certificate x with
      | none => none
      | some c =>
        if RawParser.verify (mark F) (mark c) then some true
        else if checkR R p F c then some false else none
    else none

theorem candidate_yes (R : Routine) (e : Entry) (x p F : Word) :
    candidate R e x p F = some true ↔ ∃ c,
      search e.generator x=some F ∧ search e.certificate x=some c ∧
      RawParser.verify (mark F) (mark c)=true := by
  cases hg : search e.generator x with
  | none => simp [candidate,hg]
  | some key =>
    by_cases hk : key=F
    · subst key
      cases hc : search e.certificate x with
      | none => simp [candidate,hg,hc]
      | some c =>
        cases hv : RawParser.verify (mark F) (mark c) <;>
          cases hr : checkR R p F c <;> simp [candidate,hg,hc,hv,hr]
    · simp [candidate,hg,hk]

theorem candidate_no (R : Routine) (e : Entry) (x p F : Word) :
    candidate R e x p F = some false ↔ ∃ c,
      search e.generator x=some F ∧ search e.certificate x=some c ∧
      RawParser.verify (mark F) (mark c)=false ∧ checkR R p F c=true := by
  cases hg : search e.generator x with
  | none => simp [candidate,hg]
  | some key =>
    by_cases hk : key=F
    · subst key
      cases hc : search e.certificate x with
      | none => simp [candidate,hg,hc]
      | some c =>
        cases hv : RawParser.verify (mark F) (mark c) <;>
          cases hr : checkR R p F c <;> simp [candidate,hg,hc,hv,hr]
    · simp [candidate,hg,hk]

/-- The real finite priority order, with unsuccessful stages continued.
This is interpreter chronology, not a fabricated whole-machine trace. -/
def stages (R : Routine) (es : List Entry) (x p F : Word) : List (Option Bool) :=
  es.map (fun e => candidate R e x p F)

def verdict (R : Routine) (es : List Entry) (x p F : Word) : Option Bool :=
  firstVerdict (stages R es x p F)

theorem verdict_has_native_candidate (R : Routine) (es : List Entry) (x p F : Word) (b : Bool)
    (h : verdict R es x p F=some b) :
    ∃ e ∈ es, candidate R e x p F=some b := by
  exact List.mem_map.mp (firstVerdict_some_mem h)

/-- Charge every native simulation horizon, including an R horizon
bounded by the largest possible emitted certificate. This is an upper bound
on simulation ticks, not the overhead of the future 972-row compiler. -/
def stageBudget (R : Routine) (e : Entry) (x p F : Word) : Nat :=
  ticks e.generator x + ticks e.certificate x +
    (2*p.length+2*F.length+ticks e.certificate x+4)^R.degree

def prefixBudget (R : Routine) (es : List Entry) (x p F : Word) : Nat :=
  (es.map (fun e => stageBudget R e x p F)).sum

theorem stageR_ticks_bound (R : Routine) (e : Entry) (x p F c : Word)
    (h : search e.certificate x=some c) :
    ticks R (triple p F c) ≤
       (2*p.length+2*F.length+ticks e.certificate x+4)^R.degree := by
  have hc := search_size _ _ _ h
  unfold ticks at hc ⊢
  rw [triple_length]
  apply Nat.pow_le_pow_left
  omega

theorem stage_native_budget (R : Routine) (e : Entry) (x p F c : Word)
    (h : search e.certificate x=some c) :
    ticks e.generator x + ticks e.certificate x + ticks R (triple p F c) ≤
      stageBudget R e x p F := by
  have hR := stageR_ticks_bound R e x p F c h
  unfold stageBudget
  omega

#print axioms rows_check
#print axioms rows_length
#print axioms last_output_bound
#print axioms search_exact
#print axioms search_size
#print axioms decision_yes_exact
#print axioms decision_no_exact
#print axioms search_trace
#print axioms decision_yes_trace
#print axioms pair_length
#print axioms triple_length
#print axioms candidate_yes
#print axioms candidate_no
#print axioms verdict_has_native_candidate
#print axioms stageR_ticks_bound
#print axioms stage_native_budget
end ATG.PaperII.NativeLCC

namespace ATG.PaperII.NativeLCC
open PaperI.Native

/-- Actual prefix index, not just a semantic choice of a successful entry. -/
def firstAt (R : Routine) (es : List Entry) (x p F : Word) : Option (Nat × Bool) :=
  match es with
  | [] => none
  | e::es =>
    match candidate R e x p F with
    | some b => some (0,b)
    | none => (firstAt R es x p F).map (fun (i,b) => (i+1,b))

theorem firstAt_verdict (R : Routine) (es : List Entry) (x p F : Word) :
    (firstAt R es x p F).map Prod.snd = verdict R es x p F := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases h : candidate R e x p F with
    | none =>
      cases h' : firstAt R es x p F <;> simp [firstAt,verdict,stages,h,h'] at *
      · exact ih
      · simp [firstVerdict] at *
        exact ih
    | some b => simp [firstAt,verdict,stages,h,firstVerdict]

theorem firstAt_exact (R : Routine) (es : List Entry) (x p F : Word) (i : Nat) (b : Bool)
    (h : firstAt R es x p F = some (i,b)) :
    (∃ e, es[i]?=some e ∧ candidate R e x p F=some b) ∧
    ∀ j < i, ∃ e, es[j]?=some e ∧ candidate R e x p F=none := by
  induction es generalizing i with
  | nil => contradiction
  | cons e es ih =>
    cases he : candidate R e x p F with
    | some c =>
      simp [firstAt,he] at h
      obtain ⟨hi,hb⟩ := h
      subst i
      subst c
      exact ⟨⟨e,rfl,he⟩,fun j hj => False.elim (Nat.not_lt_zero _ hj)⟩
    | none =>
      cases hf : firstAt R es x p F with
      | none => simp [firstAt,he,hf] at h
      | some q =>
        rcases q with ⟨k,c⟩
        simp [firstAt,he,hf] at h
        rcases h with ⟨hi,hb⟩
        subst i
        subst c
        rcases ih k hf with ⟨⟨r,hr,hv⟩,hall⟩
        refine ⟨⟨r,hr,hv⟩,?_⟩
        intro j hj
        cases j with
        | zero => exact ⟨e,rfl,he⟩
        | succ j => exact hall j (by omega)

/-- A successful positive stage yields two genuine checked native packed
search histories (literal generated key and returned checking assignment). -/
theorem positive_stage_actual_traces (R : Routine) (e : Entry) (x p F : Word)
    (h : candidate R e x p F=some true) :
    ∃ c zg zc, RawParser.verify (mark F) (mark c)=true ∧
      search e.generator x=some F ∧ search e.certificate x=some c ∧
      checkPackedTrace .search e.generator.code (mark x) (ticks e.generator x) zg=true ∧
      checkPackedTrace .search e.certificate.code (mark x) (ticks e.certificate x) zc=true := by
  rcases (candidate_yes R e x p F).mp h with ⟨c,hg,hc,hv⟩
  rcases search_trace _ _ _ hg with ⟨_,zg,_,_,_,hzg,_⟩
  rcases search_trace _ _ _ hc with ⟨_,zc,_,_,_,hzc,_⟩
  exact ⟨c,zg,zc,hv,hg,hc,hzg,hzc⟩

/-- A negative candidate requires a real native YES by the negative
certificate checker, rather than absence of an assignment. -/
theorem negative_stage_actual_traces (R : Routine) (e : Entry) (x p F : Word)
    (h : candidate R e x p F=some false) :
    ∃ c zg zc zr, RawParser.verify (mark F) (mark c)=false ∧
      search e.generator x=some F ∧ search e.certificate x=some c ∧
      decision R (triple p F c)=some true ∧
      checkPackedTrace .search e.generator.code (mark x) (ticks e.generator x) zg=true ∧
      checkPackedTrace .search e.certificate.code (mark x) (ticks e.certificate x) zc=true ∧
      checkPackedTrace .decision R.code (mark (triple p F c)) (ticks R (triple p F c)) zr=true := by
  rcases (candidate_no R e x p F).mp h with ⟨c,hg,hc,hv,hr⟩
  have hR : decision R (triple p F c)=some true := by
    simpa [checkR] using hr
  rcases search_trace _ _ _ hg with ⟨_,zg,_,_,_,hzg,_⟩
  rcases search_trace _ _ _ hc with ⟨_,zc,_,_,_,hzc,_⟩
  rcases decision_yes_trace _ _ hR with ⟨_,zr,_,_,hzr,_⟩
  exact ⟨c,zg,zc,zr,hv,hg,hc,hR,hzg,hzc,hzr⟩

/-- A fixed finite list has an explicit polynomial in the combined input
size that bounds the exact sum of native-clock budgets. -/
def stageMajorant (R : Routine) (e : Entry) (B : Nat) : Nat :=
  B^e.generator.degree + B^e.certificate.degree +
    (2*B+B^e.certificate.degree+4)^R.degree
def prefixMajorant (R : Routine) (es : List Entry) (B : Nat) : Nat :=
  (es.map (fun e => stageMajorant R e B)).sum

theorem stage_majorant (R : Routine) (e : Entry) (x p F : Word) (B : Nat)
    (hB : x.length+p.length+F.length+2 ≤ B) :
    stageBudget R e x p F ≤ stageMajorant R e B := by
  have hg : ticks e.generator x ≤ B^e.generator.degree := Nat.pow_le_pow_left (by omega) _
  have hc : ticks e.certificate x ≤ B^e.certificate.degree := Nat.pow_le_pow_left (by omega) _
  have hr : (2*p.length+2*F.length+ticks e.certificate x+4)^R.degree ≤
      (2*B+B^e.certificate.degree+4)^R.degree := Nat.pow_le_pow_left (by omega) _
  unfold stageBudget stageMajorant
  omega

theorem prefix_majorant (R : Routine) (es : List Entry) (x p F : Word) (B : Nat)
    (hB : x.length+p.length+F.length+2 ≤ B) :
    prefixBudget R es x p F ≤ prefixMajorant R es B := by
  induction es with
  | nil => simp [prefixBudget,prefixMajorant]
  | cons e es ih =>
    unfold prefixBudget prefixMajorant at *
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (stage_majorant R e x p F B hB) ih

#print axioms firstAt_verdict
#print axioms firstAt_exact
#print axioms positive_stage_actual_traces
#print axioms negative_stage_actual_traces
#print axioms stage_majorant
#print axioms prefix_majorant
end ATG.PaperII.NativeLCC

namespace ATG.PaperII.NativeLCC
open PaperI.Native

def out (r : Routine) (x : Word) : Word := (search r x).getD []
def totalRoutine (r : Routine) : Prop := ∀ x, ∃ w,search r x=some w

theorem total_out (r : Routine) (h : totalRoutine r) (x : Word) :
    search r x=some (out r x) := by
  rcases h x with ⟨w,hw⟩
  simp [out,hw]

def entryAt (gs hs : Nat → Routine) (p : Nat × Nat) : Entry :=
  ⟨gs p.1,hs p.2⟩

def markV (F a : Word) : Bool := RawParser.verify (mark F) (mark a)

theorem candidate_link (gs hs : Nat→Routine) (r : Routine) (p : Word→Word)
    (hg : ∀ j,totalRoutine (gs j)) (hh : ∀ j,totalRoutine (hs j))
    (i : Nat) (j : Nat × Nat) (x : Word) :
    candidate r (entryAt gs hs j) x (p x) (out (gs i) x) =
      ATG.PaperII.candidate (fun k => out (gs k)) (fun k => out (hs k))
        markV (fun x => checkR r (p x)) i j x := by
  simp [candidate,entryAt,total_out (gs j.1) (hg j.1) x,
    total_out (hs j.2) (hh j.2) x,ATG.PaperII.candidate,markV]

theorem verdict_link (gs hs : Nat→Routine) (r : Routine) (p : Word→Word)
    (hg : ∀ j,totalRoutine (gs j)) (hh : ∀ j,totalRoutine (hs j))
    (i : Nat) (l : List (Nat × Nat)) (x : Word) :
    verdict r (l.map (entryAt gs hs)) x (p x) (out (gs i) x) =
      firstVerdict (l.map (fun j =>
        ATG.PaperII.candidate (fun k => out (gs k)) (fun k => out (hs k))
          markV (fun x => checkR r (p x)) i j x)) := by
  unfold verdict stages
  congr 1
  rw [List.map_map]
  apply List.map_congr_left
  intro j _
  exact candidate_link gs hs r p hg hh i j x

/-- The abstract LCC finite-prefix theorem now applies to actual native
clocked routine outputs. The actual first successful index exists on a
large event. No single compiled controller table or hull is asserted. -/
theorem real_native_lcc_prefix (U : Large Word) (gs hs : Nat→Routine)
    (r : Routine) (p : Word→Word)
    (hg : ∀ j,totalRoutine (gs j)) (hh : ∀ j,totalRoutine (hs j))
    (hc : LCC U (fun k => out (gs k)) (fun k => out (hs k))
      markV (fun x => checkR r (p x))) (i : Nat) :
    ∃ (a b : Nat) (v : Bool),
      (v=true ↔ Positive U (fun k => out (gs k)) (fun k => out (hs k)) markV i) ∧
      ∀ l : List (Nat × Nat), (i,a)∈l → (i,b)∈l →
        U.mem (fun x => ∃ j,firstAt r (l.map (entryAt gs hs)) x (p x) (out (gs i) x)
          =some (j,v)) := by
  rcases lcc_finite_prefix U (fun k => out (gs k)) (fun k => out (hs k))
    markV (fun x => checkR r (p x)) hc i with ⟨a,b,v,hv,hlist⟩
  refine ⟨a,b,v,hv,?_⟩
  intro l ha hb
  apply U.mono _ (hlist l ha hb)
  intro x hx
  rw [←verdict_link gs hs r p hg hh i l x,←firstAt_verdict] at hx
  cases h : firstAt r (l.map (entryAt gs hs)) x (p x) (out (gs i) x) with
  | none => simp [h] at hx
  | some q =>
    rcases q with ⟨j,c⟩
    simp [h] at hx
    exact ⟨j,by simp [hx]⟩

#print axioms total_out
#print axioms candidate_link
#print axioms verdict_link
#print axioms real_native_lcc_prefix
end ATG.PaperII.NativeLCC
