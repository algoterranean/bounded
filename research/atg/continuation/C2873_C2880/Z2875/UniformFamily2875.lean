import PaperII
namespace Z2875
open ATG.PaperII
abbrev Checker:=Word→Word→Bool
structure FamilyBridge where
  form : Nat→Word
  ordinary : Checker
  cert : Checker
  resolution : Nat→Word
  output : Word→Word→Option Nat
  count : Word→Nat
  res_ok : ∀n,ordinary (form n) (resolution n)=true
  exact_all : ∀n w,cert (form n) w=true→
      ∀x:Word,x.length=n→output x w=some (count x)

def SizeTransfer (P Q:Checker)(R:Nat→Nat):Prop:=
  ∀F z,P F z=true→∃w,Q F w=true∧w.length≤R (max F.length z.length)

-- The crucial switch from input-specific proofs to ONE proof per INPUT
-- LENGTH. This is enough for nonuniform circuits, even without an FP
-- algorithm constructing this proof or enumerating satisfying witnesses.
theorem one_proof_per_length (B:FamilyBridge)(R:Nat→Nat)
    (hs:SizeTransfer B.ordinary B.cert R)(n:Nat):
    ∃w,w.length≤R (max (B.form n).length (B.resolution n).length) ∧
      ∀x:Word,x.length=n→B.output x w=some (B.count x):=by
  obtain ⟨w,hw,hl⟩:=hs (B.form n) (B.resolution n) (B.res_ok n)
  exact ⟨w,hl,B.exact_all n w hw⟩

theorem advice_sequence (B:FamilyBridge)(R:Nat→Nat)
    (hs:SizeTransfer B.ordinary B.cert R):
    ∃advice:Nat→Word,
      (∀n,(advice n).length≤R (max (B.form n).length (B.resolution n).length)) ∧
      (∀x:Word,B.output x (advice x.length)=some (B.count x)):=by
  classical
  let a:Nat→Word:=fun n=>Classical.choose (one_proof_per_length B R hs n)
  exact ⟨a,(fun n=>(Classical.choose_spec (one_proof_per_length B R hs n)).1),
      fun x=>(Classical.choose_spec (one_proof_per_length B R hs x.length)).2 x rfl⟩

-- Conditional finite prefix fidelity. At ANY bad reachable prefix, the
-- local discrepancy argument extends it to a rejecting seed. Perfect
-- acceptance blocks every such prefix, not only the first round.
theorem all_prefix_exact {Seed Prefix:Type}(Accept:Seed→Bool)(Reach:Prefix→Prop)
    (Exact:Prefix→Prop)
    (extension:∀p,Reach p→¬Exact p→∃r,Accept r=false)
    (perfect:∀r,Accept r=true):
    ∀p,Reach p→Exact p:=by
  classical
  intro p hp
  by_cases h:Exact p
  · exact h
  · obtain ⟨r,hr⟩:=extension p hp h
    rw [perfect r] at hr
    contradiction

#print axioms one_proof_per_length
#print axioms advice_sequence
#print axioms all_prefix_exact
end Z2875
