import Reuse2652
import PaperII
namespace ATG.G2652.Native
open ATG.PaperII ATG.G2636 ATG.G2644 ATG.G2652
abbrev Z := Bool×Bool
def W (f : Word) (z : Z) : Bool := RawParser.verify f [z.1,z.2,true]
def cCNF : CNF := [[⟨0,true⟩],[⟨1,true⟩,⟨1,false⟩],[⟨2,true⟩,⟨2,false⟩]]
def c (x : Bool×Bool) (u : Bool) : Bool := RawParser.verify (encodeCNF cCNF) [x.1,x.2,u,true]
theorem c_eval (x : Bool×Bool) (u : Bool) : c x u=x.1 := by
  rcases x with ⟨a,b⟩; cases a <;> cases b <;> cases u <;> decide
-- Two genuinely repeated demands. Second outer C-side public point
-- depends on the first unknown witness bit. Last ex outputs the second reply.
def S (h : List (Reply Bool Z)) : Proposal (Bool×Bool) Bool Z :=
  match h with
  | [] => .univ (true,false)
  | [a] => .univ (true,a.2.1)
  | _::b::_ => .ex (false,true) false b.2

theorem exact_repeat (f : Word) (z : Z) (hz : W f z=true) :
    reuse S c (W f) (false,(false,false)) [false,true] z 3 []=some z := by
  simp [reuse,S,firstC,c_eval,successB,hz]

def tree : QueryTree Z :=
  .ask Prod.fst
    (.ask Prod.snd (.leaf (some (false,false))) (.leaf (some (false,true))))
    (.ask Prod.snd (.leaf (some (true,false))) (.leaf (some (true,true))))

theorem tree_exact (z : Z) : tree.trace z 2=some z := by
  rcases z with ⟨a,b⟩; cases a <;> cases b <;> rfl

theorem repeated_oracle_complete (f : Word) (z : Z) (hz : W f z=true) :
    querySolve (W f) tree 2=true := querySolve_complete (W f) tree z z 2 (tree_exact z) hz

theorem repeated_oracle_decides (f : Word) :
    querySolve (W f) tree 2=true ↔ ∃ z,W f z=true := by
  constructor
  · exact querySolve_sound (W f) tree 2
  · rintro ⟨z,hz⟩
    exact repeated_oracle_complete f z hz

def positive : Word := encodeCNF [[⟨0,true⟩],[⟨1,false⟩]]
def negative : Word := encodeCNF [[⟨0,true⟩],[⟨0,false⟩],[⟨1,true⟩,⟨1,false⟩]]
theorem exact_native_yes : querySolve (W positive) tree 2=true := by decide
theorem exact_native_no : querySolve (W negative) tree 2=false := by decide
theorem native_low_budget : querySolve (W positive) tree 1=false := by decide
#print axioms c_eval
#print axioms exact_repeat
#print axioms tree_exact
#print axioms repeated_oracle_complete
#print axioms repeated_oracle_decides
end ATG.G2652.Native
