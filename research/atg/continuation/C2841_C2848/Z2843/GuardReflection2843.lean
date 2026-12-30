import PaperII
namespace Z2843
open ATG.PaperII
abbrev Checker:=Word→Word→Bool
def Sound (P:Checker):Prop:=∀F z,P F z=true→∀a,RawParser.verify F a=false
def Complete (P:Checker):Prop:=∀F,(∃f,RawParser.parse F=some f)→
    (∀a,RawParser.verify F a=false)→∃z,P F z=true

-- Literal fixed satisfiable CNF and its actual marked witness.
def badTarget:Word:=encodeCNF []
def badWitness:Word:=[true]
theorem bad_target_sat:RawParser.verify badTarget badWitness=true:=by
  apply (RawParser.verify_iff _ _).mpr
  exact ⟨[],rfl,[],rfl,by decide⟩
theorem bad_target_parse:RawParser.parse badTarget=some []:=RawParser.parse_complete []

-- Each true-branch record encodes an attempted violation of R:
-- if R fails it becomes a purported proof of the fixed satisfiable CNF.
-- The false tag retains original complete CR proof channel.
def guard (P:Checker)(R:Word→Bool)(F z:Word):Bool:=
  match z with
  | []=>false
  | false::w=>P F w
  | true::w=>(F==badTarget) && !R w

theorem guard_tag (P:Checker)(R:Word→Bool)(F z:Word):
    guard P R F (false::z)=P F z:=rfl

theorem guard_sound_iff (P:Checker)(R:Word→Bool):
    Sound (guard P R)↔Sound P ∧ ∀w,R w=true:=by
  constructor
  · intro h
    refine ⟨?_,?_⟩
    · intro F z hz a
      exact h F (false::z) hz a
    · intro w
      cases hr:R w with
      | true=>rfl
      | false=>
        have ht:guard P R badTarget (true::w)=true:=by simp [guard,hr]
        have hn:=h badTarget _ ht badWitness
        rw [bad_target_sat] at hn
        contradiction
  · rintro ⟨hp,hr⟩ F z hz a
    cases z with
    | nil=>simp [guard] at hz
    | cons b w=>
      cases b with
      | false=>exact hp F w hz a
      | true=>simp [guard,hr] at hz

theorem guard_complete (P:Checker)(R:Word→Bool)(hc:Complete P):
    Complete (guard P R):=by
  intro F hf hn
  obtain ⟨z,hz⟩:=hc F hf hn
  exact ⟨false::z,hz⟩

theorem guard_extensional (P:Checker)(R:Word→Bool)(hr:∀w,R w=true)
    (F z:Word):
    guard P R F z=true ↔∃w,z=false::w ∧ P F w=true:=by
  cases z with
  | nil=>simp [guard]
  | cons b w=>cases b <;> simp [guard,hr]

theorem guard_forward (P:Checker)(R:Word→Bool)(F z:Word)(hz:P F z=true):
    guard P R F (false::z)=true∧(false::z).length=z.length+1:=⟨hz,rfl⟩

theorem guard_reverse (P:Checker)(R:Word→Bool)(hr:∀w,R w=true)(F z:Word)
    (hz:guard P R F z=true):
    P F z.tail=true∧z.tail.length≤z.length:=by
  obtain ⟨w,rfl,hw⟩:=(guard_extensional P R hr F z).mp hz
  exact ⟨hw,by simp⟩

-- Strong quantitative preservation: exact minimal certificate bound is shifted 1.
theorem guard_bounded_exact (P:Checker)(R:Word→Bool)(hr:∀w,R w=true)(F:Word)(k:Nat):
    (∃z,z.length≤k+1∧guard P R F z=true)↔
    (∃w,w.length≤k∧P F w=true):=by
  constructor
  · rintro ⟨z,hz,ha⟩
    obtain ⟨w,rfl,hw⟩:=(guard_extensional P R hr F z).mp ha
    exact ⟨w,by simp at hz;omega,hw⟩
  · rintro ⟨w,hw,ha⟩
    exact ⟨false::w,by simp;omega,ha⟩

-- No need to assume the universal guard in order to identify every
-- accepted bad-branch proof as a literal witness of failure of R.
theorem guard_poison_exact (P:Checker)(R:Word→Bool)(F w:Word):
    guard P R F (true::w)=true↔F=badTarget∧R w=false:=by
  cases hr:R w <;> simp [guard,hr]

theorem single_fault_witness (P:Checker)(R:Word→Bool)(w:Word)(hr:R w=false):
    guard P R badTarget (true::w)=true ∧
      RawParser.verify badTarget badWitness=true:=
  ⟨by simp [guard,hr],bad_target_sat⟩

#print axioms bad_target_sat
#print axioms bad_target_parse
#print axioms guard_tag
#print axioms guard_sound_iff
#print axioms guard_complete
#print axioms guard_extensional
#print axioms guard_forward
#print axioms guard_reverse
#print axioms guard_bounded_exact
#print axioms guard_poison_exact
#print axioms single_fault_witness
end Z2843
