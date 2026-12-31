import Std
namespace ATG.Path3283

variable {S:Type}
def advance (states curr:List S)(e:S→S→Bool) : List S :=
  states.filter (fun q=>curr.any (fun p=>e p q))

theorem advance_spec (states curr:List S)(e:S→S→Bool)(q:S) :
    q∈advance states curr e ↔ q∈states∧∃ p∈curr,e p q=true := by
  simp [advance,List.mem_filter,List.any_eq_true]

def scan (states:List S) : List (S→S→Bool)→List S→List S
  | [],curr => curr
  | e::es,curr => scan states es (advance states curr e)

def semantic (states:List S) : List (S→S→Bool)→(S→Prop)→S→Prop
  | [],curr => curr
  | e::es,curr => semantic states es (fun q=>q∈states∧∃ p,curr p∧e p q=true)

theorem scan_exact (states:List S)(edges:List (S→S→Bool))
    (curr:List S)(pred:S→Prop)(h:∀ p,p∈curr↔pred p)(q:S) :
    q∈scan states edges curr ↔ semantic states edges pred q := by
  induction edges generalizing curr pred with
  | nil => exact h q
  | cons e es ih =>
    apply ih
    intro p
    rw [advance_spec]
    constructor
    · rintro ⟨hp,w,hw,he⟩
      exact ⟨hp,w,(h w).mp hw,he⟩
    · rintro ⟨hp,w,hw,he⟩
      exact ⟨hp,w,(h w).mpr hw,he⟩

/-- A true signed edge bit supplies an actual positive
witness; a genuine represented witness implies its bit true. -/
theorem edge_agreement {W:Type}(edge:S→S→Bool)(V:S→S→W→Prop)
    (wit:S→S→W)(hs:∀ p q,edge p q=true→V p q (wit p q))
    (hc:∀ p q w,V p q w→edge p q=true)(p q:S) :
    edge p q=true ↔ ∃ w,V p q w := by
  exact ⟨fun h=>⟨_,hs p q h⟩,fun ⟨w,hw⟩=>hc p q w hw⟩

inductive Path (states:List S) : List (S→S→Bool)→S→S→Prop
  | nil (s:S) : Path states [] s s
  | cons {e:S→S→Bool}{es:List (S→S→Bool)}{p q z:S} :
    q∈states→e p q=true→Path states es q z→Path states (e::es) p z

theorem scan_path (states:List S)(edges:List (S→S→Bool))
    (curr:List S)(q:S) :
    q∈scan states edges curr ↔ ∃ p∈curr,Path states edges p q := by
  induction edges generalizing curr with
  | nil =>
    constructor
    · intro h; exact ⟨q,h,Path.nil q⟩
    · rintro ⟨p,hp,hh⟩
      cases hh
      exact hp
  | cons e es ih =>
    constructor
    · intro h
      obtain ⟨s,hs,ht⟩:=(ih (advance states curr e)).mp h
      obtain ⟨hm,p,hp,hpe⟩:=(advance_spec states curr e s).mp hs
      exact ⟨p,hp,Path.cons hm hpe ht⟩
    · rintro ⟨p,hp,ht⟩
      cases ht with
      | @cons _ _ _ s _ hm he hh =>
        apply (ih (advance states curr e)).mpr
        exact ⟨s,(advance_spec states curr e s).mpr ⟨hm,p,hp,he⟩,hh⟩

#print axioms scan_path
#print axioms advance_spec
#print axioms scan_exact
#print axioms edge_agreement
end ATG.Path3283
