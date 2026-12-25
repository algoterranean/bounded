import PaperII

/-!
# Paper II Rev941, §5 (partial conflict counts): finite learner-prefix theorem

This module constructs observed distinct-length lists, remembered numerical
answers, persistent blacklist and unresolved-prefix progress from supplied
finite prefix event functions. The event soundness and eventual discovery /
numeric convergence hypotheses express what an actual fair effective
dovetailer must establish. They are not proofs of existence of its native
source or polynomial certificate checker. The record-high permit and eventual
compatibility consequences below use these finite operations.
Rows and ordinals are zero-indexed; "first r" means j < r.
-/
namespace ATG.PaperII.PCMFinite

structure Events (conflict : Nat → Nat → Nat → Prop)
    (bound : Nat → Nat → Option Nat) where
  discover : Nat → Nat → Nat → Nat → Bool -- r,j,length,stage
  answer : Nat → Nat → Nat → Option Nat -- r,j,stage
  enumAt : Nat → Nat → Bool
  discover_sound : ∀ r j m s, discover r j m s = true → conflict r j m
  discover_complete : ∀ r j m, conflict r j m → ∃ s, discover r j m s = true
  answer_sound : ∀ r j s B, answer r j s = some B → bound r j = some B
  answer_complete : ∀ r j B, (∃ m, conflict r j m) →
    bound r j = some B → ∃ s, answer r j s = some B
  enum_eventually : ∀ r, ∃ n, ∀ s, n ≤ s → enumAt r s = true

variable {conflict : Nat → Nat → Nat → Prop}
variable {bound : Nat → Nat → Option Nat}
variable (E : Events conflict bound)

/-- Limit observations to lengths ≤ stage, a harmless extra delay. This
    yields an actual sorted duplicate-free list even for repeated events. -/
def observed (r j s : Nat) : List Nat :=
  (List.range (s+1)).filter fun m =>
    (List.range (s+1)).any fun t => E.discover r j m t

theorem observed_iff {r j s m : Nat} :
    m ∈ observed E r j s ↔ m ≤ s ∧ ∃ t, t ≤ s ∧ E.discover r j m t = true := by
  simp [observed, List.mem_filter, List.any_eq_true, Nat.lt_succ_iff]

theorem observed_nodup (r j s : Nat) : (observed E r j s).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

theorem observed_sound {r j s m : Nat} (hm : m ∈ observed E r j s) :
    conflict r j m := by
  obtain ⟨_, t, _, ht⟩ := (observed_iff E).mp hm
  exact E.discover_sound r j m t ht

theorem observed_mono {r j s t : Nat} (hst : s ≤ t) :
    ∀ m ∈ observed E r j s, m ∈ observed E r j t := by
  intro m hm
  obtain ⟨hms, w, hws, h⟩ := (observed_iff E).mp hm
  exact (observed_iff E).mpr ⟨by omega,w,by omega,h⟩

theorem observed_eventually {r j m : Nat} (hm : conflict r j m) :
    ∃ n, ∀ s, n ≤ s → m ∈ observed E r j s := by
  obtain ⟨t,ht⟩ := E.discover_complete r j m hm
  exact ⟨max m t, fun s h => (observed_iff E).mpr ⟨by omega,t,by omega,ht⟩⟩

/-- First numerical output seen. Nonnumerical/undefined output is none. -/
def known (r j s : Nat) : Option Nat :=
  (List.range (s+1)).findSome? (E.answer r j)

theorem known_sound {r j s B : Nat} (h : known E r j s = some B) :
    bound r j = some B := by
  obtain ⟨l,t,l',_,ht,_⟩ := List.findSome?_eq_some_iff.mp h
  exact E.answer_sound r j t B ht

theorem known_of_answer {r j s t B : Nat} (hts : t ≤ s)
    (h : E.answer r j t = some B) : known E r j s = some B := by
  cases he : known E r j s with
  | none =>
    have hnone := List.findSome?_eq_none_iff.mp he t
      (List.mem_range.mpr (by omega))
    rw [h] at hnone
    contradiction
  | some C =>
    have hB := E.answer_sound r j t B h
    have hC := known_sound E he
    rw [hB] at hC
    simpa using hC.symm

theorem known_eventually {r j B : Nat} (hc : ∃ m, conflict r j m)
    (hb : bound r j = some B) :
    ∃ n, ∀ s, n ≤ s → known E r j s = some B := by
  obtain ⟨t,ht⟩ := E.answer_complete r j B hc hb
  exact ⟨t,fun s hs => known_of_answer E hs ht⟩

theorem known_none {r j s : Nat} (h : bound r j = none) :
    known E r j s = none := by
  cases he : known E r j s with
  | none => rfl
  | some B =>
    have hb := known_sound E he
    rw [h] at hb
    contradiction

/-- Cardinal bound for a no-duplicate list contained in a covering list. -/
theorem nodup_subset_length {xs ys : List Nat} (hx : xs.Nodup)
    (hsub : ∀ m ∈ xs, m ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => simp
  | cons a xs ih =>
    have hnd := List.nodup_cons.mp hx
    have ha : a ∈ ys := hsub a (by simp)
    have htail : ∀ m ∈ xs, m ∈ ys.erase a := by
      intro m hm
      have hne : m ≠ a := by
        intro he
        subst m
        exact hnd.1 hm
      exact (List.mem_erase_of_ne hne).mpr (hsub m (by simp [hm]))
    have hlen := ih hnd.2 htail
    rw [List.length_erase_of_mem ha] at hlen
    have hy : 0 < ys.length := List.length_pos_of_mem ha
    simp only [List.length_cons]
    omega

def invalidAt (r s : Nat) : Bool :=
  (List.range (s+1)).any fun j =>
    match known E r j s with
    | none => false
    | some B => decide (B < (observed E r j s).length)

def flagged (r s : Nat) : Bool :=
  (List.range (s+1)).any (invalidAt E r)

theorem invalidAt_iff {r s : Nat} :
    invalidAt E r s = true ↔
      ∃ j, j ≤ s ∧ ∃ B, known E r j s = some B ∧
        B < (observed E r j s).length := by
  simp only [invalidAt,List.any_eq_true,List.mem_range,Nat.lt_succ_iff]
  apply exists_congr
  intro j
  cases h : known E r j s <;> simp

theorem flagged_iff {r s : Nat} :
    flagged E r s = true ↔ ∃ t, t ≤ s ∧ invalidAt E r t = true := by
  simp [flagged,List.any_eq_true,Nat.lt_succ_iff]

theorem flagged_stays {r s t : Nat} (hst : s ≤ t)
    (h : flagged E r s = true) : flagged E r t = true := by
  obtain ⟨u,hu,hbad⟩ := (flagged_iff E).mp h
  exact (flagged_iff E).mpr ⟨u,by omega,hbad⟩

def ValidSpec (r : Nat) : Prop :=
  ∀ j, (∃ m, conflict r j m) →
    ∃ B, bound r j = some B ∧ ∃ ls : List Nat,
      ls.Nodup ∧ ls.length ≤ B ∧ ∀ m, conflict r j m → m ∈ ls

theorem valid_not_flagged {r : Nat} (hv : ValidSpec (conflict:=conflict) (bound:=bound) r)
    (s : Nat) : flagged E r s = false := by
  cases he : flagged E r s with
  | false => rfl
  | true =>
    obtain ⟨t,_,hbad⟩ := (flagged_iff E).mp he
    obtain ⟨j,_,B,hk,hlt⟩ := (invalidAt_iff E).mp hbad
    have hn : (observed E r j t) ≠ [] := by
      intro he
      simp [he] at hlt
    obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ hn
    obtain ⟨C,hC,ls,_,hle,hsub⟩ := hv j ⟨m,observed_sound E hm⟩
    have hB := known_sound E hk
    have heq : C = B := Option.some.inj (hC.symm.trans hB)
    have ho := nodup_subset_length (observed_nodup E r j t)
      (fun m hm => hsub m (observed_sound E hm))
    omega

/-- Distinct rows of arbitrarily many conflict lengths supply finite
    no-duplicate lists above any numerical bound. -/
theorem infinite_many (S : Nat → Prop) (hi : InfiniteOn S) (B : Nat) :
    ∃ ls : List Nat, ls.Nodup ∧ ls.length = B ∧ ∀ m ∈ ls, S m := by
  induction B with
  | zero => exact ⟨[],by simp,by simp,by simp⟩
  | succ B ih =>
    obtain ⟨ls,hnd,hlen,hS⟩ := ih
    obtain ⟨m,hm,hsm⟩ := hi (ls.foldl max 0)
    have hbound : ∀ a ∈ ls, a ≤ ls.foldl max 0 := by
      have general : ∀ (ys : List Nat) (z : Nat), ∀ a ∈ ys, a ≤ ys.foldl max z := by
        intro ys
        induction ys with
        | nil => simp
        | cons y ys ih =>
          intro z a ha
          simp only [List.mem_cons,List.foldl_cons] at ha ⊢
          rcases ha with rfl | ha
          · rw [List.foldl_max]
            omega
          · exact ih (max z y) a ha
      exact general ls 0
    have hnot : m ∉ ls := fun h => by have := hbound m h; omega
    refine ⟨m::ls,List.nodup_cons.mpr ⟨hnot,hnd⟩,by simp [hlen],?_⟩
    intro a ha
    rcases List.mem_cons.mp ha with rfl | ha
    · exact hsm
    · exact hS a ha

/-- Every finite list of actual conflicting lengths is eventually wholly
    in the observed prefix. -/
theorem finite_list_observed {r j : Nat} (ls : List Nat)
    (h : ∀ m ∈ ls, conflict r j m) :
    ∃ s, ∀ t, s ≤ t → ∀ m ∈ ls, m ∈ observed E r j t := by
  induction ls with
  | nil => exact ⟨0,by simp⟩
  | cons a ls ih =>
    obtain ⟨s,hs⟩ := observed_eventually E (h a (by simp))
    obtain ⟨u,hu⟩ := ih (fun m hm => h m (by simp [hm]))
    refine ⟨max s u,?_⟩
    intro t ht m hm
    rcases List.mem_cons.mp hm with rfl | hm
    · exact hs t (by omega)
    · exact hu t (by omega) m hm

theorem converged_violation_flagged {r j B : Nat} (hb : bound r j = some B)
    (ls : List Nat) (hnd : ls.Nodup) (hlt : B < ls.length)
    (hc : ∀ m ∈ ls, conflict r j m) :
    ∃ n, ∀ s, n ≤ s → flagged E r s = true := by
  have hne : ls ≠ [] := by intro he; simp [he] at hlt
  obtain ⟨m,hm⟩ := List.exists_mem_of_ne_nil _ hne
  obtain ⟨a,ha⟩ := known_eventually E ⟨m,hc m hm⟩ hb
  obtain ⟨b,hb'⟩ := finite_list_observed E ls hc
  let n := max j (max a b)
  refine ⟨n,?_⟩
  intro s hs
  have hk := ha n (by dsimp [n]; omega)
  have hslist := hb' n (by dsimp [n]; omega)
  have hobs := nodup_subset_length hnd hslist
  have hi : invalidAt E r n = true := (invalidAt_iff E).mpr
    ⟨j,by dsimp [n]; omega,B,hk,by omega⟩
  exact (flagged_iff E).mpr ⟨n,hs,hi⟩

def unresolved (r j s : Nat) : Bool :=
  !(observed E r j s).isEmpty && (known E r j s).isNone

/-- First unresolved zero-index row, or cap s if none among first s. -/
def progressAux (u : Nat → Bool) : Nat → Nat
  | 0 => 0
  | s+1 => if progressAux u s < s then progressAux u s
      else if u s then s else s+1

theorem progress_le (u : Nat → Bool) (s : Nat) : progressAux u s ≤ s := by
  induction s with
  | zero => simp [progressAux]
  | succ s ih => simp only [progressAux]; split <;> (try split) <;> omega

theorem progress_mono_step (u : Nat → Bool) (s : Nat) :
    progressAux u s ≤ progressAux u (s+1) := by
  have h := progress_le u s
  simp only [progressAux]
  split <;> (try split) <;> omega

theorem progress_lower (u : Nat → Bool) (s k : Nat) (hk : k ≤ s)
    (h : ∀ j, j < k → u j = false) : k ≤ progressAux u s := by
  induction s generalizing k with
  | zero => simp [progressAux]; omega
  | succ s ih =>
    by_cases hks : k ≤ s
    · exact Nat.le_trans (ih k hks h) (progress_mono_step u s)
    · have he : k=s+1 := by omega
      have hs : s ≤ progressAux u s :=
        ih s (by omega) (fun j hj => h j (by omega))
      have eq : progressAux u s = s := by have hh := progress_le u s; omega
      have hus : u s = false := h s (by omega)
      simp [progressAux,eq,hus,he]

theorem progress_upper (u : Nat → Bool) (s j : Nat) (hj : j < s)
    (hu : u j = true) : progressAux u s ≤ j := by
  induction s with
  | zero => omega
  | succ s ih =>
    by_cases hjs : j < s
    · have hle := ih hjs
      simp only [progressAux]
      rw [if_pos (by omega : progressAux u s < s)]
      exact hle
    · have he : j = s := by omega
      subst j
      simp only [progressAux]
      by_cases hl : progressAux u s < s
      · rw [if_pos hl]; omega
      · rw [if_neg hl]
        simp [hu]

def progress (r s : Nat) : Nat := progressAux (fun j => unresolved E r j s) s

theorem finite_uniform {P : Nat → Nat → Prop} (k : Nat)
    (h : ∀ j, j < k → ∃ n, ∀ s, n ≤ s → P j s) :
    ∃ n, ∀ s, n ≤ s → ∀ j, j < k → P j s := by
  induction k with
  | zero => exact ⟨0,by omega⟩
  | succ k ih =>
    obtain ⟨a,ha⟩ := ih (fun j hj => h j (by omega))
    obtain ⟨b,hb⟩ := h k (by omega)
    refine ⟨max a b,?_⟩
    intro s hs j hj
    by_cases hlt : j < k
    · exact ha s (by omega) j hlt
    · have he : j = k := by omega
      subst j
      exact hb s (by omega)

theorem valid_row_resolves {r : Nat} (hv : ValidSpec (conflict:=conflict) (bound:=bound) r)
    (j : Nat) : ∃ n, ∀ s, n ≤ s → unresolved E r j s = false := by
  classical
  by_cases hc : ∃ m, conflict r j m
  · obtain ⟨B,hB,_⟩ := hv j hc
    obtain ⟨n,hn⟩ := known_eventually E hc hB
    exact ⟨n,fun s hs => by simp [unresolved,hn s hs]⟩
  · refine ⟨0,?_⟩
    intro s _
    have hempty : observed E r j s = [] := by
      cases he : observed E r j s with
      | nil => rfl
      | cons m ls =>
        exfalso
        apply hc
        exact ⟨m,observed_sound E (he.symm ▸ (by simp : m ∈ m::ls))⟩
    simp [unresolved,hempty]

theorem valid_progress_unbounded {r : Nat}
    (hv : ValidSpec (conflict:=conflict) (bound:=bound) r) (k : Nat) :
    ∃ n, ∀ s, n ≤ s → k ≤ progress E r s := by
  obtain ⟨n,hn⟩ := finite_uniform k (fun j _ => valid_row_resolves E hv j)
  exact ⟨max n k,fun s hs => progress_lower _ s k (by omega)
    (fun j hj => hn s (by omega) j hj)⟩

theorem missing_bound_bounded {r j : Nat} (hc : ∃ m, conflict r j m)
    (hb : bound r j = none) : EventuallyBounded (progress E r) (fun _ => True) := by
  obtain ⟨m,hm⟩ := hc
  obtain ⟨n,hn⟩ := observed_eventually E hm
  refine ⟨max n (j+1),j,?_⟩
  intro s hs _
  have mem := hn s (by omega)
  have ne : observed E r j s ≠ [] := by
    intro he
    simp [he] at mem
  have unres : unresolved E r j s = true := by
    simp [unresolved,known_none E hb,ne]
  exact progress_upper _ s j (by omega) unres

/-- Actual finite record predicate; checks all preceding neighborhood
    indices, not just the immediately preceding one. -/
def permit (S : Nat → Nat → Bool) (r m : Nat) : Bool :=
  E.enumAt r m && !(flagged E r m) && S r m &&
    (List.range m).all fun t =>
      !(S r t) || decide (progress E r t < progress E r m)

theorem permit_iff {S : Nat → Nat → Bool} {r m : Nat} :
    permit E S r m = true ↔
      E.enumAt r m = true ∧ flagged E r m = false ∧
      StrictRecord (progress E r) (fun s => S r s = true) m := by
  simp only [permit,Bool.and_eq_true,List.all_eq_true,
    List.mem_range,Bool.or_eq_true,decide_eq_true_eq,StrictRecord]
  constructor
  · rintro ⟨⟨⟨he,hflag⟩,hs⟩,hall⟩
    refine ⟨he,by simpa using hflag,hs,?_⟩
    intro j hj hsj
    rcases hall j hj with hn | hlt
    · simp [hsj] at hn
    · exact hlt
  · rintro ⟨he,hflag,hs,hall⟩
    refine ⟨⟨⟨he,by simp [hflag]⟩,hs⟩,?_⟩
    intro j hj
    by_cases hsj : S r j = true
    · exact Or.inr (hall j hj hsj)
    · exact Or.inl (by simp [Bool.eq_false_iff.mpr hsj])

theorem valid_infinite_permits {S : Nat → Nat → Bool} {r : Nat}
    (hv : ValidSpec (conflict:=conflict) (bound:=bound) r)
    (hi : InfiniteOn (fun m => S r m = true)) :
    InfiniteOn (fun m => permit E S r m = true) := by
  have unbounded : ∀ B, ∃ m, S r m = true ∧ B < progress E r m := by
    intro B
    obtain ⟨n,hn⟩ := valid_progress_unbounded E hv (B+1)
    obtain ⟨m,hm,hs⟩ := hi n
    exact ⟨m,hs,by have := hn m (by omega); omega⟩
  have hRecords := unbounded_progress_records (progress E r) (fun m => S r m = true) unbounded
  obtain ⟨start,henum⟩ := E.enum_eventually r
  intro k
  obtain ⟨m,hm,hr⟩ := hRecords (max k start)
  exact ⟨m,by omega,(permit_iff E).mpr ⟨henum m (by omega),valid_not_flagged E hv m,hr⟩⟩

/-- For every fixed (possibly invalid) spec and row, only finitely many
    actual conflict lengths can be permitted. Numeric-undefined conflict
    freezes prefix progress below that row; converged infinite conflict row
    gives an actual finite count-overflow and persistent blacklist. -/
theorem permitted_conflicts_finite (S : Nat → Nat → Bool) (r j : Nat) :
    ¬ InfiniteOn (fun m => conflict r j m ∧ permit E S r m = true) := by
  intro hi
  obtain ⟨m,_,hc,_⟩ := hi 0
  cases hb : bound r j with
  | none =>
    have hbd := missing_bound_bounded E ⟨m,hc⟩ hb
    obtain ⟨n,B,hBound⟩ := hbd
    have hbS : EventuallyBounded (progress E r) (fun m => S r m = true) :=
      ⟨n,B,fun m hm _ => hBound m hm trivial⟩
    apply bounded_progress_finite_records _ _ hbS
    intro k
    obtain ⟨t,ht,_,hp⟩ := hi k
    exact ⟨t,ht,((permit_iff E).mp hp).2.2⟩
  | some B =>
    have infc : InfiniteOn (conflict r j) := by
      intro k
      obtain ⟨t,ht,hc,_⟩ := hi k
      exact ⟨t,ht,hc⟩
    obtain ⟨ls,hnd,hlen,hc'⟩ := infinite_many _ infc (B+1)
    obtain ⟨n,hn⟩ := converged_violation_flagged E hb ls hnd (by omega) hc'
    obtain ⟨t,ht,_,hp⟩ := hi n
    have hf := hn t (by omega)
    have hf' := ((permit_iff E).mp hp).2.1
    rw [hf] at hf'
    contradiction

theorem finite_conflict_tail (S : Nat → Nat → Bool) (r j : Nat) :
    ∃ n, ∀ m, n < m → ¬ (conflict r j m ∧ permit E S r m = true) := by
  classical
  have h := permitted_conflicts_finite E S r j
  unfold InfiniteOn at h
  obtain ⟨n,hn⟩ := Classical.not_forall.mp h
  exact ⟨n,fun m hm hc => hn ⟨m,hm,hc⟩⟩

/-- Exact conflict semantics and checker-supplied finite prefix guard suffice
    for uniform eventual compatibility with EACH fixed solver j, across
    EVERY raw key/certificate. Still conditional on actual checker accepting
    only the specified records. -/
theorem uniform_eventual_compatibility {W : Type}
    (S : Nat → Nat → Bool)
    (V : W → W → Bool) (h : Nat → Nat → W)
    (Q : Nat → Nat → W → W → Bool) (R : Nat → W → W → Bool)
    (conflictExact : ∀ r j m, conflict r j m ↔
      S r m = true ∧ ∃ F c, Q r m F c = true ∧ V F (h j m) = true)
    (checker_sound : ∀ m F cert, R m F cert = true →
      ∃ r c, permit E S r m = true ∧ Q r m F c = true ∧
        ∀ j, j < r → V F (h j m) = false)
    (j : Nat) :
    ∃ n, ∀ m, n < m → ∀ F cert,
      ¬ (V F (h j m) = true ∧ R m F cert = true) := by
  have hfinite : ∀ r, r < j+1 →
      ∃ n, ∀ m, n ≤ m → ¬(conflict r j m ∧ permit E S r m = true) := by
    intro r _
    obtain ⟨n,hn⟩ := finite_conflict_tail E S r j
    exact ⟨n+1,fun m hm => hn m (by omega)⟩
  obtain ⟨n,hn⟩ := finite_uniform (j+1) hfinite
  refine ⟨n,?_⟩
  intro m hm F cert hh
  obtain ⟨r,c,hp,hq,hfirst⟩ := checker_sound m F cert hh.2
  have hr : r ≤ j := by
    by_cases hle : r ≤ j
    · exact hle
    · have hf := hfirst j (by omega)
      rw [hh.1] at hf
      contradiction
  have hs := ((permit_iff E).mp hp).2.2.1
  have hc := (conflictExact r j m).mpr ⟨hs,F,c,hq,hh.1⟩
  exact hn m (by omega) r (by omega) ⟨hc,hp⟩


/-! Conditional coverage construction for the SAME checker. The supplied
checker assumptions are the actual certificate-program obligations remaining
from the manuscript (tailoring a spec, complete permit/check histories,
and FP closure of the stated neighborhoods). No native certificate
construction is asserted by the logical lemma below. -/

section Coverage

variable {W : Type}
variable (S : Nat → Nat → Bool) (V : W → W → Bool)
variable (g h : Nat → Nat → W) (Q : Nat → Nat → W → W → Bool)
variable (R : Nat → W → W → Bool)
variable (FP : (Nat → W) → Prop) (PSet : (Nat → Prop) → Prop)
variable (PartialComputable : (Nat → Option Nat) → Prop)

/-- A tailored actual spec using the chosen PCM neighborhood and modulus. -/
def Tailoring : Prop :=
  ∀ i N b, PSet N → PartialComputable b →
    CountModulus V h (g i) N b →
    ∃ r, (∀ m, S r m = true ↔ N m) ∧ (∀ j, bound r j = b j) ∧
      (∀ j m, conflict r j m ↔ N m ∧ V (g i m) (h j m) = true) ∧
      (∀ m, N m → Q r m (g i m) (h 0 m) = true)

/-- Fixed-spec certificate construction obligation. The dummy base word
is the fixed h_0 routine; Q for a tailored spec ignores it. -/
def CertificateCompleteness : Prop :=
  ∀ r i, ∃ l, ∀ m, permit E S r m = true →
    Q r m (g i m) (h 0 m) = true →
    (∀ j, j < r → V (g i m) (h j m) = false) →
    R m (g i m) (h l m) = true

theorem pcm_cover_step
    (pcm : PCM V FP PSet h PartialComputable)
    (gFP : ∀ i, FP (g i))
    (tailored : Tailoring (conflict:=conflict) (bound:=bound) S V g h Q PSet PartialComputable)
    (certifies : CertificateCompleteness E S V g h Q R)
    (positiveP : ∀ N i j, PSet N → PSet (fun m => N m ∧ V (g i m) (h j m) = true))
    (permitP : ∀ r, PSet (fun m => permit E S r m = true))
    (tailP : ∀ N n, PSet N → PSet (fun m => N m ∧ n < m))
    (i : Nat) (N : Nat → Prop) (hP : PSet N) (hInf : InfiniteOn N) :
    ∃ N', PSet N' ∧ InfiniteOn N' ∧ (∀ m, N' m → N m) ∧
      ∃ a b, ∀ m, N' m →
        V (g i m) (h a m) = true ∨ R m (g i m) (h b m) = true := by
  rcases pcm (g i) (gFP i) N hP hInf with ⟨j,hj⟩ | hs
  · exact ⟨fun m => N m ∧ V (g i m) (h j m) = true,
      positiveP N i j hP,hj,fun m hm => hm.1,j,0,fun m hm => Or.inl hm.2⟩
  · obtain ⟨N',b,hP',hInf',hsub,hpc,hmod⟩ := hs
    obtain ⟨r,hS,hb,hC,hQ⟩ := tailored i N' b hP' hpc hmod
    have hv : ValidSpec (conflict:=conflict) (bound:=bound) r := by
      intro j hconf
      obtain ⟨m,hm⟩ := hconf
      obtain ⟨B,hB,ls,hnd,hlen,hmem⟩ := hmod j ⟨m,(hC j m).mp hm⟩
      refine ⟨B,by rw [hb j,hB],ls,hnd,hlen,?_⟩
      intro n hn
      exact hmem n ((hC j n).mp hn).1 ((hC j n).mp hn).2
    have hiS : InfiniteOn (fun m => S r m = true) := by
      intro n
      obtain ⟨m,hm,h⟩ := hInf' n
      exact ⟨m,hm,(hS m).mpr h⟩
    have hi := valid_infinite_permits E hv hiS
    have hfin : ∀ j, j < r → ∃ n, ∀ m, n ≤ m →
        ¬(conflict r j m ∧ permit E S r m = true) := by
      intro j _
      obtain ⟨n,hn⟩ := finite_conflict_tail E S r j
      exact ⟨n+1,fun m hm => hn m (by omega)⟩
    obtain ⟨n,hn⟩ := finite_uniform r hfin
    obtain ⟨l,hl⟩ := certifies r i
    refine ⟨fun m => permit E S r m = true ∧ n < m,
      tailP _ n (permitP r),?_,?_,0,l,?_⟩
    · intro k
      obtain ⟨m,hm,hp⟩ := hi (max k n)
      exact ⟨m,by omega,hp,by omega⟩
    · intro m hm
      have hs := ((permit_iff E).mp hm.1).2.2.1
      exact hsub m ((hS m).mp hs)
    · intro m hm
      have hs := ((permit_iff E).mp hm.1).2.2.1
      have hmem := (hS m).mp hs
      apply Or.inr
      apply hl m hm.1 (hQ m hmem)
      intro j hj
      cases he : V (g i m) (h j m) with
      | false => rfl
      | true =>
        exfalso
        exact hn m (by omega) j hj ⟨(hC j m).mpr ⟨hmem,he⟩,hm.1⟩

/-- A countable nested coverage-region construction is a separate ordinary
    selection argument, with no effective selection of PCM choices assumed. -/
structure Region (PSet : (Nat → Prop) → Prop) where
  pred : Nat → Prop
  isP : PSet pred
  infinite : InfiniteOn pred

structure NextRegion (PSet : (Nat → Prop) → Prop)
    (g h : Nat → Nat → W) (V : W → W → Bool) (R : Nat → W → W → Bool)
    (i : Nat) (N : Region PSet) where
  next : Region PSet
  subset : ∀ m, next.pred m → N.pred m
  a : Nat
  b : Nat
  coverage : ∀ m, next.pred m →
    V (g i m) (h a m) = true ∨ R m (g i m) (h b m) = true

theorem pcm_has_steps
    (pcm : PCM V FP PSet h PartialComputable)
    (gFP : ∀ i, FP (g i))
    (tailored : Tailoring (conflict:=conflict) (bound:=bound) S V g h Q PSet PartialComputable)
    (certifies : CertificateCompleteness E S V g h Q R)
    (positiveP : ∀ N i j, PSet N → PSet (fun m => N m ∧ V (g i m) (h j m) = true))
    (permitP : ∀ r, PSet (fun m => permit E S r m = true))
    (tailP : ∀ S n, PSet S → PSet (fun m => S m ∧ n < m)) :
    ∀ i N, Nonempty (NextRegion PSet g h V R i N) := by
  intro i N
  obtain ⟨N',hP,hInf,hsub,a,b,hcov⟩ :=
    pcm_cover_step E S V g h Q R FP PSet PartialComputable pcm gFP
      tailored certifies positiveP permitP tailP i N.pred N.isP N.infinite
  exact ⟨⟨⟨N',hP,hInf⟩,hsub,a,b,hcov⟩⟩

noncomputable def selectSteps
    (hs : ∀ i N, Nonempty (NextRegion PSet g h V R i N)) :
    ∀ i N, NextRegion PSet g h V R i N :=
  fun i N => Classical.choice (hs i N)

def buildChain (step : ∀ i N, NextRegion PSet g h V R i N)
    (initial : Region PSet) : Nat → Region PSet
  | 0 => initial
  | n+1 => (step n (buildChain step initial n)).next

theorem chain_subset (step : ∀ i N, NextRegion PSet g h V R i N)
    (initial : Region PSet) (i : Nat) :
    ∀ m, (buildChain V g h R PSet step initial (i+1)).pred m →
        (buildChain V g h R PSet step initial i).pred m :=
  (step i (buildChain V g h R PSet step initial i)).subset

theorem chain_coverage (step : ∀ i N, NextRegion PSet g h V R i N)
    (initial : Region PSet) (i : Nat) :
    ∃ a b, ∀ m, (buildChain V g h R PSet step initial (i+1)).pred m →
      V (g i m) (h a m) = true ∨ R m (g i m) (h b m) = true :=
  let chosen := step i (buildChain V g h R PSet step initial i)
  ⟨chosen.a,chosen.b,chosen.coverage⟩

theorem chain_lcc (step : ∀ i N, NextRegion PSet g h V R i N)
    (initial : Region PSet) (U : Large Nat)
    (contains : ∀ i, U.mem (buildChain V g h R PSet step initial i).pred)
    (tails : ∀ n, U.mem (fun m => n < m))
    (eventualCompat : ∀ j, ∃ n, ∀ m, n < m → ∀ F cert,
      ¬ (V F (h j m) = true ∧ R m F cert = true)) :
    LCC U g h V R := by
  constructor
  · intro i j l
    obtain ⟨n,hn⟩ := eventualCompat j
    exact U.mono (fun m hm => hn m hm (g i m) (h l m)) (tails n)
  · intro i
    obtain ⟨a,b,hcov⟩ := chain_coverage V g h R PSet step initial i
    exact ⟨a,b,U.mono hcov (contains (i+1))⟩

end Coverage


#print axioms observed_iff
#print axioms observed_nodup
#print axioms observed_sound
#print axioms observed_mono
#print axioms observed_eventually
#print axioms known_sound
#print axioms known_of_answer
#print axioms known_eventually
#print axioms known_none
#print axioms nodup_subset_length
#print axioms invalidAt_iff
#print axioms flagged_iff
#print axioms flagged_stays
#print axioms valid_not_flagged
#print axioms infinite_many
#print axioms finite_list_observed
#print axioms converged_violation_flagged
#print axioms progress_le
#print axioms progress_mono_step
#print axioms progress_lower
#print axioms progress_upper
#print axioms finite_uniform
#print axioms valid_row_resolves
#print axioms valid_progress_unbounded
#print axioms missing_bound_bounded
#print axioms permit_iff
#print axioms valid_infinite_permits
#print axioms permitted_conflicts_finite
#print axioms finite_conflict_tail
#print axioms uniform_eventual_compatibility
#print axioms pcm_cover_step
#print axioms pcm_has_steps
#print axioms chain_subset
#print axioms chain_coverage
#print axioms chain_lcc
end ATG.PaperII.PCMFinite
