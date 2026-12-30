import PaperII
namespace R2953
open ATG.PaperII
abbrev Prefix := List Bool
def extendsP (p w : Prefix) : Prop := ∃ t,w=p++t
def covers (V : Prefix→Prop) (front : List Prefix) : Prop :=
    ∀ w,V w→∃ p∈front,extendsP p w

def expand (front : List Prefix) : List Prefix :=
    front.flatMap (fun p => [p++[false],p++[true]])

theorem prune_sound (V : Prefix→Prop) (front : List Prefix) (bad : Prefix)
    (hc : covers V front) (hb : ∀ w,V w→¬extendsP bad w) :
    covers V (front.filter (· != bad)) := by
  intro w hw
  obtain ⟨p,hp,he⟩ := hc w hw
  have hn : p≠bad := by
    intro h
    subst p
    exact hb w hw he
  exact ⟨p,List.mem_filter.mpr ⟨hp,by simpa using hn⟩,he⟩

theorem expand_sound (V : Prefix→Prop) (front : List Prefix) (n m : Nat)
    (hl : ∀ p∈front,p.length=n) (hwlen : ∀ w,V w→w.length=m)
    (h : n<m) (hc : covers V front) :
    covers V (expand front) := by
  intro w hw
  obtain ⟨p,hp,t,ht⟩ := hc w hw
  cases t with
  | nil =>
    simp at ht
    subst w
    have hm:=hwlen p hw
    have hn:=hl p hp
    omega
  | cons b t =>
    refine ⟨p++[b],List.mem_flatMap.mpr ⟨p,hp,?_⟩,?_⟩
    · cases b <;> simp
    · exact ⟨t,by rw [ht,List.append_assoc];rfl⟩

theorem complete_front (V : Prefix→Prop) (front : List Prefix) (m : Nat)
    (hl : ∀ p∈front,p.length=m) (hwlen : ∀ w,V w→w.length=m)
    (hc : covers V front) {w : Prefix} (hw : V w) : w∈front := by
  obtain ⟨p,hp,t,ht⟩ := hc w hw
  have hm:=hwlen w hw
  have hn:=hl p hp
  have ht0 : t.length=0 := by rw [ht,List.length_append] at hm; omega
  have he : t=[] := List.length_eq_zero_iff.mp ht0
  simpa [ht,he] using hp

-- Actual raw checker accepts only genuine full-width Horn completion.
def choose (F : Word) (front : List Prefix) (complete : Prefix→Word) : Option Word :=
    (front.map complete).find? (RawParser.verify F)

theorem choose_sound {F front complete a} (h : choose F front complete=some a) :
    RawParser.verify F a=true := List.find?_some h

theorem choose_complete (F : Word) (V : Prefix→Prop) (front : List Prefix)
    (m : Nat) (complete : Prefix→Word)
    (hl : ∀ p∈front,p.length=m) (hwlen : ∀ w,V w→w.length=m)
    (hc : covers V front)
    (valid : ∀ w,V w→RawParser.verify F (complete w)=true)
    (hex : ∃ w,V w) :
    ∃ a,choose F front complete=some a ∧ RawParser.verify F a=true := by
  obtain ⟨w,hw⟩ := hex
  have hm := complete_front V front m hl hwlen hc hw
  cases h:choose F front complete with
  | some a=>exact ⟨a,rfl,choose_sound h⟩
  | none=>
    have hn := List.find?_eq_none.mp h (complete w) (List.mem_map.mpr ⟨w,hm,rfl⟩)
    exact False.elim (hn (valid w hw))

-- Represented length floor for all random-word inputs to an
-- oracle-expanded polynomial-output list constructor.
theorem no_short_annotation {X : Type} (len : X→Nat)
    (decisive : X→Prop) (bound : Nat)
    (floor : ∀ x,decisive x→bound<len x)
    (menus : X→List X) (small : ∀ r x,x∈menus r→len x≤bound) :
    ∀ r x,x∈menus r→¬decisive x := by
  intro r x hx hd
  have h1:=floor x hd
  have h2:=small r x hx
  omega

#print axioms prune_sound
#print axioms expand_sound
#print axioms complete_front
#print axioms choose_sound
#print axioms choose_complete
#print axioms no_short_annotation
end R2953
