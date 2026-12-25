import PaperIIPCMEvents

/-!
Literal finite search rounds for the PCM event log. Each macro round
exhausts bounded indices and bounded binary words. This gives effective
enumerability of the claimed events with explicit partial-program
numeric-step assumptions. Macro rounds are NOT elementary machine
steps: the genuine outside learner must interleave/serialize their
actual computations, and the native permit checker uses an elementary
bounded prefix rather than executing a macro round in unit time.
-/
namespace ATG.PaperII.PCMDovetail
open PCMFiniteLog

def words : Nat → List Word
  | 0 => [[]]
  | s+1 => words s ++ (words s).map (false::·) ++ (words s).map (true::·)

theorem words_mono_step (s : Nat) (w : Word) : w ∈ words s → w ∈ words (s+1) := by
  intro hw
  simp only [words,List.mem_append]
  exact Or.inl (Or.inl hw)

theorem words_mono {s t : Nat} (h : s ≤ t) (w : Word) (hw : w ∈ words s) :
    w ∈ words t := by
  induction t with
  | zero =>
    have hs : s=0 := by omega
    simpa [hs] using hw
  | succ t ih =>
    by_cases hst : s ≤ t
    · exact words_mono_step t w (ih hst)
    · have he : s=t+1 := by omega
      simpa [he] using hw

theorem word_enumerated (w : Word) : ∃ n, ∀ s, n ≤ s → w ∈ words s := by
  induction w with
  | nil =>
    exact ⟨0,fun s hs => words_mono hs [] (by simp [words])⟩
  | cons bit w ih =>
    obtain ⟨n,hn⟩ := ih
    refine ⟨n+1,?_⟩
    intro s hs
    have hw : w ∈ words n := hn n (by omega)
    apply words_mono hs (bit::w)
    cases bit <;> simp [words,List.mem_map,hw]

variable (S : Nat → Nat → Bool)
variable (Q : Nat → Nat → Word → Word → Bool)
variable (V : Word → Word → Bool) (h : Nat → Nat → Word)

def conflict (r j m : Nat) : Prop :=
  S r m = true ∧ ∃ F c, Q r m F c = true ∧ V F (h j m) = true

def candidate (r j m s : Nat) : Bool :=
  S r m && (words s).any fun F => (words s).any fun c =>
    Q r m F c && V F (h j m)

theorem candidate_sound {r j m s : Nat}
    (hc : candidate S Q V h r j m s = true) : conflict S Q V h r j m := by
  simp only [candidate,Bool.and_eq_true,List.any_eq_true] at hc
  obtain ⟨hs,F,_,c,_,hq,hv⟩ := hc
  exact ⟨hs,F,c,hq,hv⟩

theorem candidate_eventually {r j m : Nat}
    (hc : conflict S Q V h r j m) :
    ∃ n, ∀ s, n ≤ s → candidate S Q V h r j m s = true := by
  obtain ⟨hs,F,c,hq,hv⟩ := hc
  obtain ⟨a,ha⟩ := word_enumerated F
  obtain ⟨b,hb⟩ := word_enumerated c
  refine ⟨max a b,?_⟩
  intro s hsn
  simp only [candidate,Bool.and_eq_true,List.any_eq_true]
  exact ⟨hs,F,ha s (by omega),c,hb s (by omega),hq,hv⟩

/-- Literal finite triple of row/length indices. -/
def triples (s : Nat) : List (Nat × Nat × Nat) :=
  (List.range (s+1)).flatMap fun r =>
    (List.range (s+1)).flatMap fun j =>
      (List.range (s+1)).map fun m => (r,j,m)

theorem mem_triples {s r j m : Nat} :
    (r,j,m) ∈ triples s ↔ r ≤ s ∧ j ≤ s ∧ m ≤ s := by
  simp only [triples,List.mem_flatMap,List.mem_map,List.mem_range,Nat.lt_succ_iff,Prod.mk.injEq]
  constructor
  · rintro ⟨a,ha,b,hb,c,hc,rfl,rfl,rfl⟩
    exact ⟨ha,hb,hc⟩
  · rintro ⟨hr,hj,hm⟩
    exact ⟨r,hr,j,hj,m,hm,rfl,rfl,rfl⟩

def conflictRound (s : Nat) : List Event :=
  ((triples s).filter fun t => candidate S Q V h t.1 t.2.1 t.2.2 s).map
    fun t => .conflict t.1 t.2.1 t.2.2

theorem conflictRound_iff {s r j m : Nat} :
    Event.conflict r j m ∈ conflictRound S Q V h s ↔
      r ≤ s ∧ j ≤ s ∧ m ≤ s ∧ candidate S Q V h r j m s = true := by
  simp only [conflictRound,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨⟨a,b,c⟩,⟨hm,hv⟩,he⟩
    cases he
    obtain ⟨ha,hb,hc⟩ := mem_triples.mp hm
    exact ⟨ha,hb,hc,hv⟩
  · rintro ⟨hr,hj,hm,hv⟩
    exact ⟨(r,j,m),⟨mem_triples.mpr ⟨hr,hj,hm⟩,hv⟩,rfl⟩

/-- Complete list of literal conflict events through a finite macro round. -/
def conflictsThrough (s : Nat) : List Event :=
  (List.range (s+1)).flatMap (conflictRound S Q V h)

theorem conflictsThrough_sound {s r j m : Nat}
    (hm : Event.conflict r j m ∈ conflictsThrough S Q V h s) :
    conflict S Q V h r j m := by
  obtain ⟨t,_,ht⟩ := List.mem_flatMap.mp hm
  exact candidate_sound S Q V h ((conflictRound_iff S Q V h).mp ht).2.2.2

theorem conflictsThrough_complete {r j m : Nat}
    (hc : conflict S Q V h r j m) :
    ∃ s, Event.conflict r j m ∈ conflictsThrough S Q V h s := by
  obtain ⟨n,hn⟩ := candidate_eventually S Q V h hc
  let s := max n (max r (max j m))
  refine ⟨s,List.mem_flatMap.mpr ⟨s,by simp,?_⟩⟩
  exact (conflictRound_iff S Q V h).mpr
    ⟨by dsimp [s]; omega,by dsimp [s]; omega,by dsimp [s]; omega,
      hn s (by dsimp [s]; omega)⟩

def rowSeen (r j s : Nat) : Bool :=
  (conflictsThrough S Q V h s).any fun e =>
    match e with
    | .conflict r' j' _ => decide (r = r' ∧ j = j')
    | _ => false

theorem rowSeen_of_conflict {r j m s : Nat}
    (hc : Event.conflict r j m ∈ conflictsThrough S Q V h s) :
    rowSeen S Q V h r j s = true :=
  List.any_eq_true.mpr ⟨_,hc,by simp⟩

variable (b : Nat → Nat → Option Nat)
variable (numericStep : Nat → Nat → Nat → Option Nat)

/-- The numeric-step oracle here is a *supplied bounded simulation
interface*, not a new ability to decide partial program convergence. -/
def numericRound (s : Nat) : List Event :=
  (List.range (s+1)).flatMap fun r =>
    (List.range (s+1)).filterMap fun j =>
      if rowSeen S Q V h r j s then
        ((List.range (s+1)).findSome? (numericStep r j)).map
          (Event.numeric r j)
      else none

def round (s : Nat) : List Event :=
  (List.range (s+1)).map Event.enumerated ++
    conflictRound S Q V h s ++ numericRound S Q V h numericStep s

def logAt (s : Nat) : List Event :=
  (List.range (s+1)).flatMap (round S Q V h numericStep)

theorem log_mono {s t : Nat} (hst : s ≤ t) :
    ∀ e ∈ logAt S Q V h numericStep s, e ∈ logAt S Q V h numericStep t := by
  intro e he
  obtain ⟨u,hu,hem⟩ := List.mem_flatMap.mp he
  exact List.mem_flatMap.mpr ⟨u,List.mem_range.mpr (by have := List.mem_range.mp hu; omega),hem⟩

/- The next refinement can connect numericRound and logAt to PCMFiniteLog.Log;
the soundness/complete proofs for numeric observations must use the explicit
bounded-step semantic hypotheses, not assume partial program convergence.
-/

#print axioms words_mono
#print axioms word_enumerated
#print axioms candidate_sound
#print axioms candidate_eventually
#print axioms mem_triples
#print axioms conflictRound_iff
#print axioms conflictsThrough_sound
#print axioms conflictsThrough_complete
#print axioms rowSeen_of_conflict
#print axioms log_mono

end ATG.PaperII.PCMDovetail
