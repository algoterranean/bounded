import Std
namespace ATG.Profile3275

def budget : List Nat→Nat
  | [] => 1
  | m::ms => (m+1)*budget ms

def profiles : List Nat→List (List Nat)
  | [] => [[]]
  | m::ms => (List.range (m+1)).flatMap (fun j=>(profiles ms).map (j::·))

def admissible : List Nat→List Nat→Prop
  | [],[] => True
  | m::ms,c::cs => c≤m ∧ admissible ms cs
  | _,_ => False

theorem budget_pos (ms:List Nat) : 0<budget ms := by
  induction ms with
  | nil => decide
  | cons m ms ih => exact Nat.mul_pos (by omega) ih

theorem map_flat_length {A B:Type}(xs:List A)(f:A→List B)(k:Nat)
    (h:∀ x∈xs,(f x).length=k) :
    (xs.flatMap f).length=xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    rw [h x (by simp),ih (fun y hy=>h y (List.mem_cons_of_mem _ hy))]
    omega

theorem profiles_length (ms:List Nat) : (profiles ms).length=budget ms := by
  induction ms with
  | nil => rfl
  | cons m ms ih =>
    simp only [profiles,budget]
    rw [map_flat_length _ _ (profiles ms).length]
    · simp [ih]
    · intro j hj; simp

theorem profiles_complete (ms cs:List Nat) (h:admissible ms cs) :
    cs∈profiles ms := by
  induction ms generalizing cs with
  | nil =>
    cases cs with
    | nil => simp [profiles]
    | cons c cs => contradiction
  | cons m ms ih =>
    cases cs with
    | nil => contradiction
    | cons c cs =>
      obtain ⟨hc,ht⟩:=h
      apply List.mem_flatMap.mpr
      refine ⟨c,List.mem_range.mpr (by omega),?_⟩
      exact List.mem_map.mpr ⟨cs,ih cs ht,rfl⟩

theorem profiles_sound (ms cs:List Nat)(h:cs∈profiles ms) :
    admissible ms cs := by
  induction ms generalizing cs with
  | nil =>
    simp only [profiles,List.mem_singleton] at h
    rw [h];exact True.intro
  | cons m ms ih =>
    obtain ⟨c,hc,ht⟩:=List.mem_flatMap.mp h
    obtain ⟨ds,hd,he⟩:=List.mem_map.mp ht
    rw [←he]
    exact ⟨by have hlt:=List.mem_range.mp hc;omega,ih ds hd⟩

inductive LexGreater : List Nat→List Nat→Prop
  | head {a b:Nat}(h:b<a)(xs ys:List Nat) : LexGreater (a::xs) (b::ys)
  | tail {xs ys:List Nat}(a:Nat) : LexGreater xs ys→LexGreater (a::xs) (a::ys)

theorem prefix_repair (pre oldSuffix newSuffix:List Nat)(a b:Nat)
    (h:a<b) : LexGreater (pre++b::newSuffix) (pre++a::oldSuffix) := by
  induction pre with
  | nil => exact LexGreater.head h _ _
  | cons c cs ih => exact LexGreater.tail c ih

/-- The roster has exact feasibility signs and one actual transcript
for every positive profile. A lex-max positive profile excludes
every represented repair that increases one batch count. -/
theorem roster_excludes_repair {T:Type}
    (caps:List Nat)(profile:T→List Nat)(valid:T→Prop)
    (mask:List Nat→Bool)
    (sound:∀ c,c∈profiles caps→∀ t,valid t→profile t=c→mask c=true)
    (t:T)(pre suffix:List Nat)(a:Nat)
    (hprof:profile t=pre++a::suffix)
    (hmax:∀ c,c∈profiles caps→mask c=true→¬LexGreater c (profile t))
    (repair:∃ u b su,valid u∧admissible caps (profile u)∧
      profile u=pre++b::su∧a<b) : False := by
  obtain ⟨u,b,su,hu,hc,he,hlt⟩:=repair
  have hm:=profiles_complete caps (profile u) hc
  apply hmax (profile u) hm (sound _ hm u hu rfl)
  rw [he,hprof]
  exact prefix_repair pre suffix su a b hlt

#print axioms budget_pos
#print axioms map_flat_length
#print axioms profiles_length
#print axioms profiles_complete
#print axioms profiles_sound
#print axioms prefix_repair
#print axioms roster_excludes_repair
end ATG.Profile3275
