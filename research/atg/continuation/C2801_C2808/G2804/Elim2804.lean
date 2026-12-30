import PaperII
namespace ATG.PaperII.Elim2804
open Selector

def good (c : List Literal) (w : Word) : Prop :=
  ∃ l ∈ c, litTrue w l = true

def res (P N : CNF) : CNF := P.flatMap fun p=>N.map fun n=>p++n

theorem good_append (p n : List Literal) (w : Word) :
    good (p++n) w ↔ good p w ∨ good n w := by
  unfold good
  constructor
  · rintro ⟨l,hl,ht⟩
    rcases List.mem_append.mp hl with hp | hn
    · exact Or.inl ⟨l,hp,ht⟩
    · exact Or.inr ⟨l,hn,ht⟩
  · rintro (⟨l,hl,ht⟩ | ⟨l,hl,ht⟩)
    · exact ⟨l,List.mem_append_left _ hl,ht⟩
    · exact ⟨l,List.mem_append_right _ hl,ht⟩

theorem res_body (P N : CNF) (w : Word) :
    bodyTrue (res P N) w ↔
      ∀ p ∈ P, ∀ n ∈ N, good p w ∨ good n w := by
  constructor
  · intro h p hp n hn
    have hm : p++n ∈ res P N :=
      List.mem_flatMap.mpr ⟨p,hp,List.mem_map.mpr ⟨n,hn,rfl⟩⟩
    exact (good_append p n w).mp (h _ hm)
  · intro h c hc
    obtain ⟨p,hp,h⟩ := List.mem_flatMap.mp hc
    obtain ⟨n,hn,rfl⟩ := List.mem_map.mp h
    exact (good_append p n w).mpr (‹∀ p ∈ P, ∀ n ∈ N, good p w ∨ good n w› p hp n hn)

/-- Exact Boolean support contraction at a binary pivot. -/
theorem one_bit_projection (P N : CNF) (w : Word) :
    bodyTrue (res P N) w ↔
      ∃ b : Bool, (∀ p ∈ P,b=true ∨ good p w) ∧
                 (∀ n ∈ N,b=false ∨ good n w) := by
  rw [res_body]
  constructor
  · intro h
    classical
    by_cases hp : ∀ p ∈ P, good p w
    · exact ⟨false,fun p hm=>Or.inr (hp p hm),fun n hn=>Or.inl rfl⟩
    · obtain ⟨p,hp⟩ := Classical.not_forall.mp hp
      have hm : p∈P := by
        apply Classical.byContradiction
        intro hnot
        exact hp (fun hem => False.elim (hnot hem))
      have hng : ¬good p w := fun hg=>hp (fun _=>hg)
      exact ⟨true,fun p hm=>Or.inl rfl,
        fun n hn=>Or.inr ((h p hm n hn).resolve_left hng)⟩
  · rintro ⟨b,hp,hn⟩ p hm n hnm
    cases b
    · exact Or.inl ((hp p hm).resolve_left (by decide))
    · exact Or.inr ((hn n hnm).resolve_left (by decide))

theorem good_set_other (p : List Literal) (w : Word) (i : Nat) (b : Bool)
    (h : ∀ l ∈ p,l.zeroBasedName ≠ i) :
    good p (w.set i b) ↔ good p w := by
  have he : ∀l ∈ p, litTrue (w.set i b) l = litTrue w l := by
    intro l hl
    simp [litTrue,List.getElem?_set_ne (show i ≠ l.zeroBasedName from Ne.symm (h l hl))]
  unfold good
  constructor
  · rintro ⟨l,hl,ht⟩; exact ⟨l,hl,(he l hl).symm ▸ ht⟩
  · rintro ⟨l,hl,ht⟩; exact ⟨l,hl,(he l hl) ▸ ht⟩

theorem pivot_good (p : List Literal) (w : Word) (i : Nat) (sg b : Bool)
    (hi:i<w.length) (h : ∀ l∈p,l.zeroBasedName ≠ i) :
    good (⟨i,sg⟩::p) (w.set i b) ↔ b=sg ∨ good p w := by
  have hp : litTrue (w.set i b) ⟨i,sg⟩ = (b==sg) := by
    simp [litTrue,List.getElem?_set_self hi]
  unfold good at *
  simp only [List.mem_cons]
  constructor
  · rintro ⟨l,rfl|hl,ht⟩
    · exact Or.inl (by simpa [hp] using ht)
    · exact Or.inr ((good_set_other p w i b h).mp ⟨l,hl,ht⟩)
  · rintro (hb|hw)
    · exact ⟨⟨i,sg⟩,Or.inl rfl,by rw [hp,hb]; simp⟩
    · obtain ⟨l,hl,ht⟩ := (good_set_other p w i b h).mpr hw
      exact ⟨l,Or.inr hl,ht⟩

def bucket (i:Nat) (P N : CNF) : CNF :=
  (P.map fun p=>⟨i,true⟩::p) ++ (N.map fun n=>⟨i,false⟩::n)

theorem bucket_projection (P N : CNF) (w : Word) (i : Nat)
    (hi:i<w.length)
    (hp:∀ p∈P, ∀ l∈p,l.zeroBasedName ≠ i)
    (hn:∀ n∈N, ∀ l∈n,l.zeroBasedName ≠ i) :
    bodyTrue (res P N) w ↔ ∃ b:Bool,bodyTrue (bucket i P N) (w.set i b) := by
  rw [one_bit_projection]
  constructor
  · rintro ⟨b,h1,h2⟩
    refine ⟨b,?_⟩
    intro c hc
    rcases List.mem_append.mp hc with hP|hN
    · obtain ⟨p,hm,rfl⟩ := List.mem_map.mp hP
      exact (pivot_good p w i true b hi (hp p hm)).mpr (h1 p hm)
    · obtain ⟨n,hm,rfl⟩ := List.mem_map.mp hN
      exact (pivot_good n w i false b hi (hn n hm)).mpr (h2 n hm)
  · rintro ⟨b,hb⟩
    refine ⟨b,?_,?_⟩
    · intro p hm
      have hmem : ⟨i,true⟩::p ∈ bucket i P N :=
        List.mem_append_left _ (List.mem_map.mpr ⟨p,hm,rfl⟩)
      exact (pivot_good p w i true b hi (hp p hm)).mp (hb _ hmem)
    · intro n hm
      have hmem : ⟨i,false⟩::n ∈ bucket i P N :=
        List.mem_append_right _ (List.mem_map.mpr ⟨n,hm,rfl⟩)
      exact (pivot_good n w i false b hi (hn n hm)).mp (hb _ hmem)

#print axioms good_append
#print axioms res_body
#print axioms one_bit_projection
#print axioms good_set_other
#print axioms pivot_good
#print axioms bucket_projection
end ATG.PaperII.Elim2804
