import Std
namespace Cycle1152

/-- A relative negative checker is ambiently sound when internal witnesses
reflect ambient satisfiability. -/
theorem negate_by_reflection {A I : Prop} (internalSound : ¬ I)
    (reflect : A → I) : ¬ A := fun h => internalSound (reflect h)

variable {ι C F W : Type}

/-- A filter abstracted to predicates and only the operations needed here. -/
structure LargeOps (L : (ι → Prop) → Prop) : Prop where
  top : L (fun _ => True)
  inter : ∀ {P Q}, L P → L Q → L (fun i => P i ∧ Q i)
  mono : ∀ {P Q}, L P → (∀ i, P i → Q i) → L Q

theorem finite_safety (L : (ι → Prop) → Prop) (hL : LargeOps L)
    (entries : List C) (safe : C → ι → Prop)
    (h : ∀ c ∈ entries, L (safe c)) :
    L (fun i => ∀ c ∈ entries, safe c i) := by
  induction entries with
  | nil =>
    exact hL.mono hL.top (fun _ _ c hc => by simp at hc)
  | cons c cs ih =>
    have h1 := h c (by simp)
    have h2 := ih (fun d hd => h d (by simp [hd]))
    exact hL.mono (hL.inter h1 h2) (by
      intro i hi d hd
      rcases List.mem_cons.mp hd with e|e
      · subst d; exact hi.1
      · exact hi.2 d e)

theorem ambient_certificate_safety (L : (ι → Prop) → Prop) (hL : LargeOps L)
    (accept badAmbient badInternal : ι → Prop)
    (comp : L (fun i => accept i → ¬badInternal i))
    (reflect : L (fun i => badAmbient i → badInternal i)) :
    L (fun i => accept i → ¬badAmbient i) :=
  hL.mono (hL.inter comp reflect) (fun _ h ha hb => h.1 ha (h.2 hb))

structure Entry (ι F W : Type) where
  cap : ι → Nat
  accept : ι → Bool
  out : ι → F → W

def eligible (sz : F → Nat) (i : ι) (f : F) (c : Entry ι F W) : Bool :=
  c.accept i && decide (sz f ≤ c.cap i)

def pick (sz : F → Nat) (i : ι) (f : F) : List (Entry ι F W) → Option (Entry ι F W)
  | [] => none
  | c :: cs => if eligible sz i f c then some c else pick sz i f cs

theorem pick_eligible (sz : F → Nat) (i : ι) (f : F) (cs : List (Entry ι F W))
    (c : Entry ι F W) (h : pick sz i f cs = some c) :
    c ∈ cs ∧ c.accept i = true ∧ sz f ≤ c.cap i := by
  induction cs with
  | nil => simp [pick] at h
  | cons a as ih =>
    by_cases he : eligible sz i f a = true
    · simp [pick,he] at h
      subst c
      exact ⟨by simp, by simpa [eligible] using he⟩
    · have he2 : pick sz i f as = some c := by simpa [pick,he] using h
      obtain ⟨hm,ha,hb⟩ := ih he2
      exact ⟨by simp [hm],ha,hb⟩

theorem pick_exists (sz : F → Nat) (i : ι) (f : F) (cs : List (Entry ι F W))
    (h : ∃ c ∈ cs, c.accept i = true ∧ sz f ≤ c.cap i) :
    ∃ c, pick sz i f cs = some c := by
  induction cs with
  | nil => simp at h
  | cons a as ih =>
    by_cases he : eligible sz i f a = true
    · exact ⟨a,by simp [pick,he]⟩
    · obtain ⟨c,hc,ha,hb⟩ := h
      rcases List.mem_cons.mp hc with e|e
      · subst c
        have : eligible sz i f a = true := by simp [eligible,ha,hb]
        contradiction
      · obtain ⟨c',h'⟩ := ih ⟨c,e,ha,hb⟩
        exact ⟨c',by simpa [pick,he] using h'⟩

def safeEntry (sz : F → Nat) (V : ι → F → W → Prop) (c : Entry ι F W) (i : ι) : Prop :=
  c.accept i = true → ∀ f, sz f ≤ c.cap i → ((∃ w,V i f w) → V i f (c.out i f))

/-- Safety of each fixed candidate on a large set plus a uniform fixed
prefix coverage event gives simultaneous ambient correctness on an
entire window, even for unrepresented formula sequences. -/
theorem large_uniform_window (L : (ι → Prop) → Prop) (hL : LargeOps L)
    (sz : F → Nat) (V : ι → F → W → Prop) (cs : List (Entry ι F W))
    (b : ι → Nat)
    (safe : ∀ c ∈ cs, L (safeEntry sz V c))
    (cover : L (fun i => ∃ c ∈ cs, c.accept i = true ∧ b i ≤ c.cap i)) :
    L (fun i => ∀ f, sz f ≤ b i → ∃ c, pick sz i f cs = some c ∧
      (V i f (c.out i f) ↔ ∃ w,V i f w)) := by
  have hall := finite_safety L hL cs (safeEntry sz V) safe
  apply hL.mono (hL.inter hall cover)
  intro i hi f hf
  obtain ⟨c,hc,ha,hb⟩ := hi.2
  obtain ⟨d,hd⟩ := pick_exists sz i f cs ⟨c,hc,ha,Nat.le_trans hf hb⟩
  obtain ⟨hm,ht,hs⟩ := pick_eligible sz i f cs d hd
  refine ⟨d,hd,?_⟩
  exact ⟨fun hp => ⟨d.out i f,hp⟩, hi.1 d hm ht f hs⟩

#print axioms negate_by_reflection
#print axioms finite_safety
#print axioms ambient_certificate_safety
#print axioms pick_eligible
#print axioms pick_exists
#print axioms large_uniform_window
end Cycle1152
