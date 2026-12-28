import Diagram
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteDiagram1470
namespace TraceJump1492

def badChain (f : Config → Config) : List Config → Option Nat
  | [] => none
  | [_] => none
  | a::b::tail => if b=f a then (badChain f (b::tail)).map Nat.succ else some 0

theorem badChain_none (f : Config → Config) (Z : List Config) :
    badChain f Z = none ↔ checkChain f Z = true := by
  induction Z with
  | nil => simp [badChain,checkChain]
  | cons a as ih =>
    cases as with
    | nil => simp [badChain,checkChain]
    | cons b bs =>
      by_cases h : b=f a
      · subst b
        simpa [badChain,checkChain] using ih
      · simp [badChain,checkChain,h]

def actualBad (f : Config → Config) (Z : List Config) (i : Nat) : Prop :=
  ∃ a b, Z[i]? = some a ∧ Z[i+1]? = some b ∧ b ≠ f a

theorem badChain_some (f : Config → Config) (Z : List Config) (i : Nat)
    (h : badChain f Z = some i) : actualBad f Z i := by
  induction Z generalizing i with
  | nil => simp [badChain] at h
  | cons a as ih =>
    cases as with
    | nil => simp [badChain] at h
    | cons b bs =>
      by_cases e : b=f a
      · subst b
        cases hb : badChain f (f a::bs) with
        | none => simp [badChain,hb] at h
        | some j =>
          simp [badChain,hb] at h
          subst i
          obtain ⟨u,v,hu,hv,hn⟩ := ih j hb
          exact ⟨u,v,by simpa using hu,by simpa [Nat.add_assoc,Nat.succ_eq_add_one] using hv,hn⟩
      · simp [badChain,e] at h
        subst i
        exact ⟨a,b,by simp,by simp,e⟩

-- True original physical first terminal at horizon q, then tamper only one late row.
def fixture (q j : Nat) : Bool × Bool × Option Nat × Bool :=
  let H := ATG.PaperII.PositiveNativeRecord1276.Standalone.simple q q
  let E := markedCode .decision H
  let F := Ftaut
  let Z := configs H F q
  let old := Z.getD j (initial .decision (some H) q)
  let bad := Z.set j {old with state:=q+1}
  let W := packed H F q
  let W' := packTrace .decision q (raw F).length q (rankRows q)
                    (bad.map (encodeWire .decision q (raw F).length q))
  (checkPackedTrace .decision E F q W,
   checkPackedTrace .decision E F q W',
   badChain (step .decision (some H) (raw F)) bad,
   endpoint H F q == q)
#eval fixture 12 9
#print axioms badChain_none
#print axioms badChain_some
end TraceJump1492
