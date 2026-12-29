import Std
namespace ROOT2143

theorem no_transport {F K W C : Type}
    (vf : F → W → Prop) (vk : K → C → Prop)
    (f : F) (k : K) (w : W) (c : C)
    (project : vf f w → vk k c) (bad : ¬ vk k c) :
    ¬ vf f w := fun hw => bad (project hw)

theorem yes_transport {F K A B : Type}
    (vf : F → B → Prop) (vk : K → A → Prop)
    (f : F) (k : K) (a : A) (lift : A → B)
    (sound : ∀ b, vk k b → vf f (lift b))
    (ha : vk k a) : ∃ w, vf f w :=
  ⟨lift a, sound a ha⟩

inductive Path {X : Type} (step : X → X → Prop) : X → X → Prop where
  | refl (x) : Path step x x
  | cons {x y z} : step x y → Path step y z → Path step x z

theorem quotient_path {X Y : Type}
    (matching : X → Y → Prop)
    (compact : X → X → Prop) (raw : Y → Y → Prop)
    (lift : ∀ x x' y, matching x y → compact x x' →
      ∃ y', raw y y' ∧ matching x' y') :
    ∀ x x', Path compact x x' → ∀ y, matching x y →
      ∃ y', Path raw y y' ∧ matching x' y' := by
  intro x x' p
  induction p with
  | refl x =>
    intro y h
    exact ⟨y, Path.refl y, h⟩
  | cons hs _ ih =>
    intro y h
    obtain ⟨y1, hy1, hm⟩ := lift _ _ _ h hs
    obtain ⟨y2, h₂, hm₂⟩ := ih y1 hm
    exact ⟨y2, Path.cons hy1 h₂, hm₂⟩

theorem repeat_reply {F K A P : Type} (norm : F → K)
    (get : K → A) (packet : F → A → P) {f g : F}
    (same : f = g) : packet f (get (norm f)) = packet g (get (norm g)) := by
  rw [same]

theorem discrepancy_bound (a0 a1 wrong0 wrong1 hit0 hit1 e eta cov : Nat)
    (decomp0 : a0 = wrong0 + hit0) (decomp1 : a1 = wrong1 + hit1)
    (d0 : hit0 ≤ wrong0 + 2 * eta) (d1 : hit1 ≤ wrong1 + 2 * eta)
    (w0 : wrong0 ≤ e) (w1 : wrong1 ≤ e) (hcov : cov ≤ a0 + a1) :
    cov ≤ 4 * e + 4 * eta := by
  omega

abbrev Clause := List (Nat × Bool)
def clauseSat (a : Nat → Bool) (c : Clause) : Prop :=
  ∃ l ∈ c, a l.1 = l.2
def cnfSat (a : Nat → Bool) (f : List Clause) : Prop :=
  ∀ c ∈ f, clauseSat a c

theorem clause_membership (a : Nat → Bool) (c d : Clause)
    (h : ∀ l, l ∈ c ↔ l ∈ d) : clauseSat a c ↔ clauseSat a d := by
  constructor
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, (h l).mp hl, hv⟩
  · rintro ⟨l, hl, hv⟩
    exact ⟨l, (h l).mpr hl, hv⟩

theorem taut_clause (a : Nat → Bool) (c : Clause) (i : Nat)
    (h0 : (i,false) ∈ c) (h1 : (i,true) ∈ c) : clauseSat a c := by
  cases b : a i
  · exact ⟨(i,false),h0,b⟩
  · exact ⟨(i,true),h1,b⟩

theorem duplicate_taut_padding (a : Nat → Bool) (f g : List Clause)
    (cover : ∀ c ∈ f, ∃ d ∈ g, ∀ l, l ∈ c ↔ l ∈ d)
    (back : ∀ d ∈ g, (∃ i, (i,false) ∈ d ∧ (i,true) ∈ d) ∨
                       ∃ c ∈ f, ∀ l, l ∈ c ↔ l ∈ d) :
    cnfSat a f ↔ cnfSat a g := by
  constructor
  · intro hf d hd
    rcases back d hd with ht | hc
    · obtain ⟨i,h0,h1⟩ := ht
      exact taut_clause a d i h0 h1
    · obtain ⟨c,hcm,hm⟩ := hc
      exact (clause_membership a c d hm).mp (hf c hcm)
  · intro hg c hc
    obtain ⟨d,hd,hm⟩ := cover c hc
    exact (clause_membership a c d hm).mpr (hg d hd)

#print axioms clause_membership
#print axioms taut_clause
#print axioms duplicate_taut_padding

#print axioms no_transport
#print axioms yes_transport
#print axioms quotient_path
#print axioms repeat_reply
#print axioms discrepancy_bound
end ROOT2143
