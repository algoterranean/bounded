import ChainAlias3105
namespace LocalProof3113
open ATG.PaperII Root3103 ChainAlias3105

inductive Mode where
  | initial (b:Bool)
  | known (b:Bool)
  | unknown

def Allowed : Mode → Bool → Bool → Prop
  | .initial b,x,y => x=b ∨ y=false
  | .known b,_,y => y=b
  | .unknown,_,_ => True

def Check (m:Mode)(c:Option Bool)(t:Table) : Prop :=
  ∀ x y, Allowed m x y → ∀ b, c=some b → t x y=b

def nextMode : Option Bool → Mode
  | none => .unknown
  | some b => .known b

def next (a:Word)(t:Table) : Word :=
  a++[t (a[0]?.getD false) (a[a.length-1]?.getD false)]

def Good (m:Mode) (a:Word) : Prop :=
  Allowed m (a[0]?.getD false) (a[a.length-1]?.getD false)

theorem next_len (a:Word)(t:Table) : (next a t).length=a.length+1 := by simp [next]

theorem output_claim (m:Mode)(a:Word)(c:Option Bool)(t:Table)
    (hg:Good m a)(hc:Check m c t)(b:Bool)(h:c=some b) :
    (next a t)[a.length]?=some b := by
  have he := hc _ _ hg _ h
  simp [next,he]

theorem next_good (m:Mode)(a:Word)(c:Option Bool)(t:Table)
    (hg:Good m a)(hc:Check m c t) : Good (nextMode c) (next a t) := by
  cases c with
  | none => trivial
  | some b =>
    have h := output_claim m a (some b) t hg hc b rfl
    unfold Good nextMode Allowed
    rw [next_len]
    rw [show a.length+1-1=a.length by omega,h]
    rfl

def H (c:Option Bool) : List Literal :=
  match c with
  | some false => [⟨0,true⟩,⟨0,false⟩]
  | some true => [⟨0,false⟩,⟨0,true⟩]
  | none => [⟨0,true⟩,⟨0,false⟩,⟨0,true⟩]

def U (z:Nat)(c:Option Bool) : CNF :=
  match c with | none => [] | some b => [[⟨z,b⟩]]

def extend (F:CNF)(c:Option Bool)(t:Table) : CNF :=
  F ++ [H c] ++ gates 0 (formulaWidth F-1) (formulaWidth F) t ++ U (formulaWidth F) c

theorem header_valid (a:Word)(h:0<a.length)(c:Option Bool) :
    ∃ l∈H c, litTrue a l=true := by
  have ha := List.getElem?_eq_getElem h
  cases c with
  | none =>
    cases hv:a[0] with
    | false => exact ⟨⟨0,false⟩,by simp [H],by simp [litTrue,ha,hv]⟩
    | true => exact ⟨⟨0,true⟩,by simp [H],by simp [litTrue,ha,hv]⟩
  | some b =>
    cases hv:a[0] with
    | false => exact ⟨⟨0,false⟩,by cases b <;> simp [H],by simp [litTrue,ha,hv]⟩
    | true => exact ⟨⟨0,true⟩,by cases b <;> simp [H],by simp [litTrue,ha,hv]⟩

theorem extend_width (F:CNF)(h:2≤formulaWidth F)(c:Option Bool)(t:Table) :
    formulaWidth (extend F c t)=formulaWidth F+1 := by
  apply Nat.le_antisymm
  · apply Selector.width_le
    intro cl hc l hl
    simp only [extend,List.mem_append,List.mem_singleton] at hc
    rcases hc with ((hc|rfl)|hc)|hc
    · have := Selector.literal_lt_width hc hl;omega
    · cases c with
      | none => simp [H] at hl;rcases hl with rfl|rfl|rfl <;> simp <;> omega
      | some b => cases b <;> simp [H] at hl <;> rcases hl with rfl|rfl <;> simp <;> omega
    · simp only [gates,List.mem_cons,List.not_mem_nil,or_false] at hc
      rcases hc with rfl|rfl|rfl|rfl <;>
        simp only [gcl,List.mem_cons,List.not_mem_nil,or_false] at hl <;>
        rcases hl with rfl|rfl|rfl <;> simp <;> omega
    · cases c with
      | none => simp [U] at hc
      | some b => simp [U] at hc;subst cl;simp at hl;subst l;simp
  · have hc : gcl 0 (formulaWidth F-1) (formulaWidth F) t false false ∈ extend F c t := by
      simp [extend,gates]
    have he := Selector.literal_lt_width hc (show (⟨formulaWidth F,t false false⟩:Literal)∈gcl 0 (formulaWidth F-1) (formulaWidth F) t false false by simp [gcl])
    simpa using Nat.succ_le_of_lt he

theorem extend_valid (F:CNF)(h:2≤formulaWidth F)(a:Word)
    (hv:semanticVerify F a=true)(m:Mode)(hg:Good m a)(c:Option Bool)(t:Table)
    (hc:Check m c t) : semanticVerify (extend F c t) (next a t)=true := by
  have hb : semanticVerify (addGate F t) (next a t)=true := evalGate_valid F h t a hv
  obtain ⟨hlen,_⟩ := (Selector.semantic_iff _ _).mp hv
  obtain ⟨_,hbody⟩ := (Selector.semantic_iff _ _).mp hb
  apply (Selector.semantic_iff _ _).mpr
  constructor
  · rw [extend_width F h c t,next_len,hlen]
  · intro cl hcl
    simp only [extend,List.mem_append,List.mem_singleton] at hcl
    rcases hcl with ((hcl|rfl)|hcl)|hcl
    · exact hbody cl (List.mem_append_left _ hcl)
    · apply header_valid
      rw [next_len];omega
    · exact hbody cl (List.mem_append_right _ hcl)
    · cases c with
      | none => simp [U] at hcl
      | some b =>
        simp [U] at hcl;subst cl
        refine ⟨⟨formulaWidth F,b⟩,by simp,?_⟩
        have he:=output_claim m a (some b) t hg hc b rfl
        simp [litTrue,←hlen,he]

theorem extend_project (F:CNF)(h:2≤formulaWidth F)(c:Option Bool)(t:Table)(w:Word)
    (hv:semanticVerify (extend F c t) w=true) :
    semanticVerify F (w.take (formulaWidth F))=true := by
  obtain ⟨hlen,hbody⟩ := (Selector.semantic_iff _ _).mp hv
  rw [extend_width F h c t] at hlen
  apply Selector.restrict_verifies F w (by omega)
  intro cl hcl
  exact hbody cl (by simp [extend,hcl])

def Valid : Mode → List (Option Bool × Table) → Prop
  | _, [] => True
  | m, (c,t)::ts => Check m c t ∧ Valid (nextMode c) ts

def framed : CNF → List (Option Bool × Table) → CNF
  | F, [] => F
  | F, (c,t)::ts => framed (extend F c t) ts

def lift : Word → List (Option Bool × Table) → Word
  | a, [] => a
  | a, (_,t)::ts => lift (next a t) ts

theorem framed_lift (F:CNF)(h:2≤formulaWidth F)(a:Word)(ha:semanticVerify F a=true)
    (m:Mode)(hg:Good m a)(ts:List (Option Bool × Table))(hc:Valid m ts) :
    semanticVerify (framed F ts) (lift a ts)=true ∧
    (lift a ts).take (formulaWidth F)=a := by
  induction ts generalizing F a m with
  | nil =>
    obtain ⟨hlen,_⟩ := (Selector.semantic_iff _ _).mp ha
    exact ⟨ha,by simp [lift,←hlen]⟩
  | cons p ts ih =>
    obtain ⟨c,t⟩:=p
    obtain ⟨hcheck,hrest⟩:=hc
    have hw := extend_width F h c t
    have hh : 2≤formulaWidth (extend F c t) := by omega
    obtain ⟨hv,ht⟩ := ih _ hh _ (extend_valid F h a ha m hg c t hcheck) _
        (next_good m a c t hg hcheck) hrest
    constructor
    · exact hv
    · change (lift (next a t) ts).take (formulaWidth F)=a
      obtain ⟨hlen,_⟩ := (Selector.semantic_iff _ _).mp ha
      calc
        (lift (next a t) ts).take (formulaWidth F) =
          ((lift (next a t) ts).take (formulaWidth (extend F c t))).take (formulaWidth F) := by
            simp [List.take_take,hw,Nat.min_eq_left (show formulaWidth F≤formulaWidth F+1 by omega)]
        _ = a := by rw [ht,←hlen];simp [next]

theorem framed_project (F:CNF)(h:2≤formulaWidth F)(ts:List (Option Bool × Table))(w:Word)
    (hv:semanticVerify (framed F ts) w=true) :
    semanticVerify F (w.take (formulaWidth F))=true := by
  induction ts generalizing F with
  | nil =>
    change semanticVerify F w=true at hv
    obtain ⟨hlen,_⟩ := (Selector.semantic_iff _ _).mp hv
    rw [←hlen];simpa using hv
  | cons p ts ih =>
    obtain ⟨c,t⟩:=p
    have hw:=extend_width F h c t
    have hh:2≤formulaWidth (extend F c t):=by omega
    have hb:=ih _ hh (by simpa [framed] using hv)
    have hp:=extend_project F h c t _ hb
    simpa [List.take_take,hw,Nat.min_eq_left (show formulaWidth F≤formulaWidth F+1 by omega)] using hp


def core (b:Bool) : CNF := [[⟨0,b⟩,⟨1,false⟩]]
theorem core_width (b:Bool) : formulaWidth (core b)=2 := by cases b <;> decide
theorem core_good (b:Bool)(a:Word)(hv:semanticVerify (core b) a=true) :
    Good (.initial b) a := by
  obtain ⟨hlen,hbody⟩:=(Selector.semantic_iff _ _).mp hv
  rw [core_width] at hlen
  obtain ⟨l,hl,ht⟩ := hbody [⟨0,b⟩,⟨1,false⟩] (by simp [core])
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
  unfold Good Allowed
  have hh0 : 0<a.length := by omega
  have hh1 : 1<a.length := by omega
  have he : a.length-1=1 := by omega
  rw [he]
  rcases hl with rfl|rfl
  · left
    simpa [litTrue,List.getElem?_eq_getElem hh0] using ht
  · right
    simpa [litTrue,List.getElem?_eq_getElem hh1] using ht

theorem marked_framed_iff (b:Bool)(ts:List (Option Bool × Table))
    (hc:Valid (.initial b) ts) :
    (∃ w,markedVerifierGraph (encodeCNF (framed (core b) ts)) w)↔
    (∃ w,markedVerifierGraph (encodeCNF (core b)) w) := by
  have h:2≤formulaWidth (core b) := by simp [core_width]
  constructor
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he := RawParser.formula_encoding_injective hk
    subst k
    have hs := framed_project _ h ts a hv
    exact ⟨a.take (formulaWidth (core b))++[true],a.take (formulaWidth (core b)),rfl,core b,rfl,hs⟩
  · rintro ⟨w,a,ha,k,hk,hv⟩
    have he := RawParser.formula_encoding_injective hk
    subst k
    have hs := (framed_lift _ h a hv _ (core_good b a hv) ts hc).1
    exact ⟨lift a ts++[true],lift a ts,rfl,framed (core b) ts,rfl,hs⟩

#print axioms core_width
#print axioms core_good
#print axioms marked_framed_iff
#print axioms output_claim
#print axioms next_good
#print axioms header_valid
#print axioms extend_width
#print axioms extend_valid
#print axioms extend_project
#print axioms framed_lift
#print axioms framed_project
end LocalProof3113
