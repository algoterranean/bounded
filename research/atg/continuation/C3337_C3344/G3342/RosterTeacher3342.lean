import Std
namespace G3342

-- Standard valuation and signed Q branch, contingent on actual
-- physical first record and clock (a separate data condition).
def Qpass {F W:Type}(Val:F→W→Prop)(f:F)(challenge answer:W)(yes:Bool):Prop :=
  if yes then Val f answer else ¬Val f challenge

theorem correctSignPass {F W:Type}(Val:F→W→Prop)(f:F)(w a:W)(v:Bool)
    (sound:v=true↔∃x,Val f x)(hy:v=true→Val f a):
    Qpass Val f w a v:=by
  cases v with
  | true=>exact hy rfl
  | false=>
    intro hw
    have hh:false=true:=sound.mpr ⟨w,hw⟩
    contradiction

theorem actualFailure {F W:Type}(Val:F→W→Prop)(f:F)(w a:W)(v:Bool)
    (hy:v=true→Val f a)(fail:¬Qpass Val f w a v):
    v=false ∧ Val f w:=by
  classical
  cases v with
  | true=>exact False.elim (fail (hy rfl))
  | false=>
    refine ⟨rfl,?_⟩
    apply Classical.byContradiction
    intro h
    exact fail h

-- Every adaptive raw query staying inside one finite code-independent
-- roster gets a genuine teacher response from the signs already fixed
-- by that dictionary. No bounds on transcript inspection are assumed.
abbrev Move (F W Z:Type) := List Z→F×W
def Passing {F W Z:Type}(Pass:F→W→Z→Prop)
    (pre:List Z) (moves:List (Move F W Z)) (answers:List Z):Prop :=
  match moves,answers with
  | [],[]=>True
  | m::ms,z::zs=>Pass (m pre).1 (m pre).2 z ∧ Passing Pass (pre++[z]) ms zs
  | _,_=>False

theorem rosterTeacher {F W Z:Type}(R:List F)(Pass:F→W→Z→Prop)
    (moves:List (Move F W Z))
    (cover:∀m∈moves,∀pre,(m pre).1∈R)
    (respond:∀f∈R,∀w,∃z,Pass f w z)(pre:List Z):
    ∃rs,Passing Pass pre moves rs ∧ rs.length=moves.length:=by
  induction moves generalizing pre with
  | nil=>exact ⟨[],trivial,rfl⟩
  | cons m ms ih=>
    have hm:∀pre,(m pre).1∈R:=cover m (by simp)
    obtain ⟨z,hz⟩:=respond (m pre).1 (hm pre) (m pre).2
    obtain ⟨zs,hzs,hl⟩:=ih (fun u hu=>cover u (List.mem_cons_of_mem _ hu)) (pre++[z])
    exact ⟨z::zs,⟨hz,hzs⟩,by simp [hl]⟩

-- One scan through original read-only input, starting left marker and
-- taking one terminal transition after the end marker, pays degree1.
theorem dictionaryClock (n d:Nat)(hd:1≤d):n+2≤(n+2)^d:=by
  have h:=Nat.pow_le_pow_right (show 0<n+2 by omega) hd
  simpa using h

#print axioms correctSignPass
#print axioms actualFailure
#print axioms rosterTeacher
#print axioms dictionaryClock
end G3342
