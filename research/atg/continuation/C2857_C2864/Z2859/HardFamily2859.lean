import PaperII
namespace Z2859
open ATG.PaperII
abbrev Checker:=Word→Word→Bool
def Sound (P:Checker):Prop:=∀F z,P F z=true→∀a,RawParser.verify F a=false
def Complete (P:Checker):Prop:=∀F,(∃f,RawParser.parse F=some f)→
    (∀a,RawParser.verify F a=false)→∃z,P F z=true

-- A fixed uniform hard generator G, with literal marked unary index proof.
-- Generator must actually output legal unsatisfiable raw CNFs. The false
-- branch keeps completeness; the true branch does not assume knowledge
-- of the generator's construction by the verifier's caller.
def familyChecker (P:Checker)(G:Nat→Word)(F z:Word):Bool:=
  match z with
  | []=>false
  | false::w=>P F w
  | true::w=>w.all id && (F==G w.length)

def namedProof (n:Nat):Word:=true::List.replicate n true

theorem family_accept (P:Checker)(G:Nat→Word)(n:Nat):
    familyChecker P G (G n) (namedProof n)=true:=by
  simp [familyChecker,namedProof]

theorem family_length (n:Nat):(namedProof n).length=n+1:=by simp [namedProof]

theorem family_sound (P:Checker)(G:Nat→Word)(hs:Sound P)
    (hg:∀n a,RawParser.verify (G n) a=false):
    Sound (familyChecker P G):=by
  intro F z hz a
  cases z with
  | nil=>simp [familyChecker] at hz
  | cons b w=>
    cases b with
    | false=>exact hs F w hz a
    | true=>
      simp only [familyChecker,Bool.and_eq_true,beq_iff_eq] at hz
      rw [hz.2]
      exact hg _ _

theorem family_complete (P:Checker)(G:Nat→Word)(hc:Complete P):
    Complete (familyChecker P G):=by
  intro F hf hu
  obtain ⟨z,hz⟩:=hc F hf hu
  exact ⟨false::z,hz⟩

-- Falsifiable properties, exact native proof certificate wrapper. R is
-- a real verifier for a supplied transcript/countercertificate. The
-- standard implication SAT(F) ⇒ absence of all R-certs must be justified.
def propertyChecker (P R:Checker)(F z:Word):Bool:=
  match z with
  | []=>false
  | false::w=>P F w
  | true::w=>R F w
theorem property_sound (P R:Checker)(hp:Sound P)(hr:Sound R):
    Sound (propertyChecker P R):=by
  intro F z hz a
  cases z with
  | nil=>simp [propertyChecker] at hz
  | cons b w=>
    cases b
    · exact hp F w hz a
    · exact hr F w hz a
theorem property_complete (P R:Checker)(hp:Complete P):Complete (propertyChecker P R):=by
  intro F hf hu
  obtain ⟨w,hw⟩:=hp F hf hu
  exact ⟨false::w,hw⟩
theorem hard_property (P R:Checker)(F:Word)(B:Nat)
    (hHard:∀z,z.length≤B+1→propertyChecker P R F z=false):
    ∀w,w.length≤B→R F w=false:=by
  intro w hw
  have h:=hHard (true::w) (by simp;omega)
  exact h

#print axioms family_accept
#print axioms family_length
#print axioms family_sound
#print axioms family_complete
#print axioms property_sound
#print axioms property_complete
#print axioms hard_property
end Z2859
