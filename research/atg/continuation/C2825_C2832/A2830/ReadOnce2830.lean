import PaperII
namespace ATG.PaperII.ReadOnce2830

/-- A layered read-once branching program. Each layer reads the next distinct
challenge bit; transitions are explicit finite state tables. -/
def follow {S : Type} (step : Nat → S → Bool → S) : Nat → S → List Bool → S
  | _, s, [] => s
  | i, s, b::bs => follow step (i+1) (step i s b) bs

def reachable {S : Type} (step : Nat → S → Bool → S) :
    Nat → S → Nat → List S
  | _, s, 0 => [s]
  | i, s, k+1 =>
    reachable step (i+1) (step i s false) k ++
    reachable step (i+1) (step i s true) k

theorem follow_mem {S : Type} (step : Nat → S → Bool → S)
    (i : Nat) (s : S) (bs : List Bool) :
    follow step i s bs ∈ reachable step i s bs.length := by
  induction bs generalizing i s with
  | nil => simp [follow,reachable]
  | cons b bs ih =>
    cases b
    · exact List.mem_append_left _ (ih (i+1) (step i s false))
    · exact List.mem_append_right _ (ih (i+1) (step i s true))

theorem mem_follow {S : Type} (step : Nat → S → Bool → S)
    (i : Nat) (s t : S) (k : Nat) (h : t ∈ reachable step i s k) :
    ∃ bs : List Bool, bs.length=k ∧ follow step i s bs=t := by
  induction k generalizing i s with
  | zero =>
    have ht : t=s := by simpa [reachable] using h
    exact ⟨[],rfl,ht.symm⟩
  | succ k ih =>
    rw [reachable,List.mem_append] at h
    cases h with
    | inl h =>
      obtain ⟨bs,hb,he⟩ := ih (i+1) (step i s false) h
      exact ⟨false::bs,by simp [hb],he⟩
    | inr h =>
      obtain ⟨bs,hb,he⟩ := ih (i+1) (step i s true) h
      exact ⟨true::bs,by simp [hb],he⟩

theorem reject_iff {S : Type} (step : Nat → S → Bool → S)
    (i : Nat) (s : S) (k : Nat) (acc : S → Bool) :
    (∀ t ∈ reachable step i s k, acc t=false) ↔
      (∀ bs : List Bool, bs.length=k → acc (follow step i s bs)=false) := by
  constructor
  · intro h bs hb
    apply h
    rw [←hb]
    exact follow_mem step i s bs
  · intro h t ht
    obtain ⟨bs,hb,he⟩ := mem_follow step i s t k ht
    rw [←he]
    exact h bs hb

/-- Actual raw verifier composition with a read-once program whose input
length is the fixed bounded challenge length. Proper equivalence witness
is explicit, not supplied by semantic SAT alone. -/
theorem native_reject_reachable {S : Type} (F : Word) (g : Word→Word)
    (step : Nat→S→Bool→S) (s : S) (k : Nat) (acc : S→Bool)
    (link : ∀ a : Word, a.length=k →
      RawParser.verify F (g a) = acc (follow step 0 s a))
    (unsat : ∀ w, RawParser.verify F w=false) :
    ∀ t ∈ reachable step 0 s k, acc t=false := by
  apply (reject_iff step 0 s k acc).mpr
  intro a ha
  rw [←link a ha]
  exact unsat (g a)

/-- Forward frontier transition invariant using merged finite state sets.
This pays only distinct reachable states per layer, not all paths. -/
theorem frontier_step {S : Type} (step : Nat→S→Bool→S)
    (i : Nat) (xs ys : List S)
    (closed : ∀ s ∈ xs, ∀ b, step i s b ∈ ys)
    (s : S) (hs : s∈xs) (b : Bool) : step i s b ∈ ys :=
  closed s hs b

/-- Explicit finite deduplicated frontier using a complete enumerated state
space. With w live bits this enumeration has 2^w states. -/
def mergeNext {S : Type} [DecidableEq S] (step : Nat→S→Bool→S)
    (i : Nat) (states xs : List S) : List S :=
  states.filter (fun t => (xs.flatMap (fun s => [step i s false,step i s true])).contains t)

theorem mergeNext_exact {S : Type} [DecidableEq S] (step : Nat→S→Bool→S)
    (i : Nat) (states xs : List S) (complete : ∀ t,t∈states)
    (t : S) :
    t∈mergeNext step i states xs ↔ ∃ s∈xs, ∃ b : Bool, step i s b=t := by
  simp only [mergeNext,List.mem_filter,List.contains_iff_mem,List.mem_flatMap]
  constructor
  · rintro ⟨_,s,hs,ht⟩
    simp only [List.mem_cons,List.mem_nil_iff,or_false] at ht
    rcases ht with h|h
    · exact ⟨s,hs,false,h.symm⟩
    · exact ⟨s,hs,true,h.symm⟩
  · rintro ⟨s,hs,b,hb⟩
    refine ⟨complete _,s,hs,?_⟩
    cases b <;> simp [←hb]

theorem mergeNext_bound {S : Type} [DecidableEq S] (step : Nat→S→Bool→S)
    (i : Nat) (states xs : List S) :
    (mergeNext step i states xs).length≤states.length :=
  List.length_filter_le _ _

#print axioms mergeNext_exact
#print axioms mergeNext_bound
#print axioms follow_mem
#print axioms mem_follow
#print axioms reject_iff
#print axioms native_reject_reachable
#print axioms frontier_step
end ATG.PaperII.ReadOnce2830
