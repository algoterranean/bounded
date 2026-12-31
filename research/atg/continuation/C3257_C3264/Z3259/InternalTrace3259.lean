import Std
namespace ATG.InternalTrace3259

variable {S Q W:Type}
variable (query:S→Q) (step:S→Bool→S) (Val:Q→W→Prop)

def feasible (s:S) : List (Bool×W)→Prop
  | [] => True
  | (b,w)::ts =>
    (b=true→Val (query s) w) ∧ feasible (step s b) ts

def exactTrace (s:S) : List (Bool×W)→Prop
  | [] => True
  | (b,w)::ts =>
    ((if b then Val (query s) w else ∀ a,¬Val (query s) a)) ∧
    exactTrace (step s b) ts

def bits (ts:List (Bool×W)) : List Bool := ts.map Prod.fst

inductive Greater : List Bool→List Bool→Prop
  | head (xs ys:List Bool) : Greater (true::xs) (false::ys)
  | tail {xs ys:List Bool}(b:Bool) : Greater xs ys→Greater (b::xs) (b::ys)

def maximal (s:S)(ts:List (Bool×W)) : Prop :=
  ∀ us,us.length=ts.length→feasible query step Val s us→
    ¬Greater (bits us) (bits ts)

theorem all_no_feasible (dummy:W)(s:S)(n:Nat) :
    feasible query step Val s (List.replicate n (false,dummy)) := by
  induction n generalizing s with
  | zero => exact True.intro
  | succ n ih =>
    exact ⟨fun h=>by contradiction,ih (step s false)⟩

/-- Every represented lex-max feasible positive-only transcript
answers INTERNAL truth exactly. No ambient truth/reflection. The
repair after a false NO uses only its actual local witness and an
all-NO suffix, with the genuine deterministic controller. -/
theorem max_exact (dummy:W)(s:S)(ts:List (Bool×W))
    (hf:feasible query step Val s ts)
    (hm:maximal query step Val s ts) :
    exactTrace query step Val s ts := by
  induction ts generalizing s with
  | nil => exact True.intro
  | cons a ts ih =>
    obtain ⟨b,w⟩:=a
    have htail:maximal query step Val (step s b) ts := by
      intro us hlen hu hg
      apply hm ((b,w)::us)
      · simp [hlen]
      · exact ⟨hf.1,hu⟩
      · exact Greater.tail b hg
    have ht:=ih (step s b) hf.2 htail
    cases b with
    | true => exact ⟨hf.1 rfl,ht⟩
    | false =>
      refine ⟨?_,ht⟩
      intro v hv
      let suffix:=List.replicate ts.length (false,dummy)
      apply hm ((true,v)::suffix)
      · simp [suffix]
      · exact ⟨fun _=>hv,all_no_feasible query step Val dummy (step s true) ts.length⟩
      · exact Greater.head _ _

theorem exact_is_feasible (s:S)(ts:List (Bool×W))
    (he:exactTrace query step Val s ts) : feasible query step Val s ts := by
  induction ts generalizing s with
  | nil => exact True.intro
  | cons a ts ih =>
    obtain ⟨b,w⟩:=a
    refine ⟨?_,ih (step s b) he.2⟩
    intro hb
    cases b with
    | false => contradiction
    | true => exact he.1

theorem exact_maximal (s:S)(ts:List (Bool×W))
    (he:exactTrace query step Val s ts) : maximal query step Val s ts := by
  induction ts generalizing s with
  | nil =>
    intro us hlen hu hg
    cases us <;> simp [bits] at *
    cases hg
  | cons a ts ih =>
    obtain ⟨b,w⟩:=a
    intro us hlen hu hg
    cases us with
    | nil => simp at hlen
    | cons c cs =>
      obtain ⟨v,z⟩:=c
      have hlen':cs.length=ts.length:=by simpa using hlen
      have hg': Greater (v::bits cs) (b::bits ts):=hg
      cases hg' with
      | head _ _ => exact he.1 z (hu.1 rfl)
      | tail _ hh =>
        exact ih (step s b) he.2 cs hlen' hu.2 hh

#print axioms all_no_feasible
#print axioms max_exact
#print axioms exact_is_feasible
#print axioms exact_maximal
end ATG.InternalTrace3259
