import Demand2644
import PaperII
namespace ATG.G2644.Native
open ATG.PaperII
open ATG.G2636 ATG.G2644
deriving instance DecidableEq for Outcome
def cCNF : CNF := [[⟨0,true⟩],[⟨1,true⟩,⟨1,false⟩]]
def c (x u : Bool) : Bool := RawParser.verify (encodeCNF cCNF) [x,u,true]
theorem c_eval (x u : Bool) : c x u=x := by cases x <;> cases u <;> decide
def W (f : Word) (z : Word) : Bool := RawParser.verify f (z++[true])
def S (f : Word) (h : List (Reply Bool Word)) : Proposal Bool Bool Word :=
  match h with
  | [] => if W f [false] then .ex false false [false] else .univ true
  | r::_ => .ex false false r.2
theorem genuine_local_win (f : Word) (h : List (Reply Bool Word))
    (hl : Legal (S f) c (W f) h) : h=[] ∨ ∃ r,h=[r] ∧ W f r.2=true := by
  induction hl with
  | nil => exact Or.inl rfl
  | @step h r hp hr ih =>
    rcases ih with rfl | ⟨r0,rfl,hW⟩
    · by_cases h0:W f [false]=true
      · simp [S,h0,refutes,c_eval] at hr
      · right
        refine ⟨r,rfl,?_⟩
        rcases r with ⟨u,z⟩
        simpa [S,h0,refutes,c_eval] using hr
    · simp [S,refutes,c_eval,hW] at hr
theorem native_local_wins (f : Word) :
    ∀ h,Legal (S f) c (W f) h → h.length<2 := by
  intro h hl
  rcases genuine_local_win f h hl with rfl|⟨r,rfl,h⟩ <;> simp
theorem native_demand_exact (f : Word) (h : W f [false]≠true) :
    run (S f) c (W f) (false,[]) [false,true] 2 [] = .demand [] true := by
  simp [run,S,h,firstC,c_eval]
theorem native_demand_reply (f : Word) (h : W f [false]≠true) (r : Reply Bool Word) :
    refutes c (W f) (S f []) r ↔ RawParser.verify f (r.2++[true])=true := by
  rcases r with ⟨u,z⟩
  simp [S,h,refutes,c_eval];rfl
def directF : Word := encodeCNF [[⟨0,false⟩]]
def demandF : Word := encodeCNF [[⟨0,true⟩]]
def unsatF : Word := encodeCNF [[⟨0,true⟩],[⟨0,false⟩]]
theorem actual_direct : run (S directF) c (W directF) (false,[]) [false,true] 2 []=.found [false] := by decide
theorem actual_positive_demand : run (S demandF) c (W demandF) (false,[]) [false,true] 2 []=.demand [] true ∧
    W demandF [true]=true := by decide
theorem actual_negative_demand : run (S unsatF) c (W unsatF) (false,[]) [false,true] 2 []=.demand [] true ∧
    W unsatF [true]=false ∧ W unsatF [false]=false := by decide
#print axioms genuine_local_win
#print axioms native_local_wins
#print axioms native_demand_exact
#print axioms native_demand_reply
end ATG.G2644.Native
