import Adaptive2636
import PaperII
namespace ATG.G2636.Native
open ATG.PaperII
open ATG.G2636
abbrev X := Bool×Word
def x0 : Word := [false,false]
def x2 : Word := [false,true]
def x1 : Word := [true,false]
def u0 : Word := [false,false]
def u1 : Word := [false,true]
def u2 : Word := [true,false]
def zbad : Word := [false]
def zgood : Word := [true]
def q0 : Reply Word Word := (u0,zbad)
def q1 : Reply Word Word := (u1,zbad)
def G : List (Reply Word Word) := [q0,q1]
def ca : CNF := [
  [⟨0,true⟩,⟨1,true⟩,⟨2,true⟩,⟨3,true⟩],
  [⟨0,true⟩,⟨1,true⟩,⟨2,true⟩,⟨3,false⟩],
  [⟨0,false⟩,⟨1,true⟩,⟨2,true⟩,⟨3,true⟩]]
def cb : CNF := [
  [⟨0,true⟩,⟨1,false⟩,⟨2,false⟩,⟨3,true⟩],
  [⟨0,false⟩,⟨1,true⟩,⟨2,true⟩,⟨3,true⟩]]
def f0 : CNF := [[⟨0,true⟩]]
def f1 : CNF := [[⟨0,true⟩],[⟨0,true⟩,⟨0,false⟩]]
def c (x : X) (u : Word) : Bool :=
  RawParser.verify (encodeCNF (if x.1 then cb else ca)) ((x.2++u)++[true])
def W (f : Bool) (z : Word) : Bool :=
  RawParser.verify (encodeCNF (if f then f1 else f0)) (z++[true])
def S (f : Bool) (h : List (Reply Word Word)) : Proposal X Word Word :=
  match h with
  | [] => .univ (false,x0)
  | a::as =>
    if a==(if f then q0 else q1) then .ex (false,x1) u0 zgood else
    if as.isEmpty then .univ (true,x2) else .ex (true,x1) u0 zgood
def greedy (f : Bool) : Nat→List (Reply Word Word)→Bool
  | 0,h => successB c (W f) (S f h)
  | k+1,h =>
    if successB c (W f) (S f h) then true else
    match (G.find? fun r=>refutesB c (W f) (S f h) r) with
    | none => false
    | some r => greedy f k (h++[r])
theorem actual_greedy_fails : greedy false 3 []=false := by native_decide
theorem actual_branch_succeeds : explore (S false) c (W false) q0 G 3 []=true := by native_decide
theorem actual_second_branch_succeeds : explore (S true) c (W true) q0 G 3 []=true := by native_decide
theorem actual_local_reply_gap :
    refutesB c (W false) (S false []) q0=true ∧
    refutesB c (W false) (S false []) q1=true ∧
    refutesB c (W false) (S false [q0]) q0=false ∧
    refutesB c (W false) (S false [q0]) q1=false ∧
    refutesB c (W false) (S false [q0]) (u2,zbad)=true ∧
    W false zgood=true := by native_decide
end ATG.G2636.Native
