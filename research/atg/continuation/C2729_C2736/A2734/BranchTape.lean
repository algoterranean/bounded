import RawInternalDegree
namespace ATG.PaperII.FixedMachine2734
open ThresholdPad2726
open ConePack

/-- Exact padded branch string: choose every one of 2b+1 bits, then
deterministically decode a proof word of length at most b. -/
def branchPad (b:Nat)(z:Word):Word :=
  List.replicate z.length true ++ (false::List.replicate (b-z.length) false) ++
  z ++ List.replicate (b-z.length) false

def branchDecode (b:Nat)(s:Word):Option Word :=
  let n := (s.takeWhile id).length
  let z := (s.drop (b+1)).take n
  if s.length==2*b+1 && n≤b && z.length==n && branchPad b z==s then some z else none

theorem branch_length (b:Nat)(z:Word)(h:z.length≤b):
    (branchPad b z).length=2*b+1 := by
  simp [branchPad];omega

theorem unary_prefix (n:Nat)(s:Word):
    ((List.replicate n true ++ false::s).takeWhile id).length=n := by
  induction n with
  | zero=>rfl
  | succ n ih=>simp [List.replicate_succ,List.takeWhile,ih]

theorem branch_prefix (b:Nat)(z:Word):
    ((branchPad b z).takeWhile id).length=z.length := by
  unfold branchPad
  rw [List.append_assoc,List.append_assoc]
  simpa using unary_prefix z.length (List.replicate (b-z.length) false++z++List.replicate (b-z.length) false)

theorem branch_payload (b:Nat)(z:Word)(h:z.length≤b):
    ((branchPad b z).drop (b+1)).take z.length=z := by
  have he:(List.replicate z.length true ++ false::List.replicate (b-z.length) false).length=b+1:=by
    simp;omega
  unfold branchPad
  rw [List.append_assoc,←he,List.drop_left]
  simp

theorem branch_roundtrip (b:Nat)(z:Word)(h:z.length≤b):
    branchDecode b (branchPad b z)=some z := by
  simp [branchDecode,branch_prefix,branch_payload _ _ h,branch_length _ _ h,h]

theorem branch_sound (b:Nat)(s z:Word)(h:branchDecode b s=some z):
    z.length≤b ∧ s.length=2*b+1 ∧ s=branchPad b z := by
  dsimp only [branchDecode] at h
  split at h
  · rename_i hh
    simp only [Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hh
    simp only [Option.some.injEq] at h
    rw [←h]
    exact ⟨by omega,hh.1.1.1,hh.2.symm⟩
  · contradiction

def budget (K:Nat)(p F:Word):Nat := (p.length+F.length+2)^K

/-- Original fixed-exterior accepted-record relation is tested on the
decoded actual guessed bits; malformed branch is a definite NO. -/
def branchTest (K:Nat)(r:PCMEnum.Routine)(p F s:Word):Bool :=
  match branchDecode (budget K p F) s with
  | none=>false
  | some c=>accepts r p F c

theorem branch_iff (K:Nat)(r:PCMEnum.Routine)(p F:Word):
    (∃ s,s.length=2*budget K p F+1 ∧ branchTest K r p F s=true) ↔
    ∃ c,c.length≤budget K p F ∧ accepts r p F c=true := by
  constructor
  · rintro ⟨s,hs,h⟩
    unfold branchTest at h
    cases hd:branchDecode (budget K p F) s with
    | none=>simp [hd] at h
    | some c=>exact ⟨c,(branch_sound _ _ _ hd).1,by simpa [hd] using h⟩
  · rintro ⟨c,hc,ha⟩
    refine ⟨branchPad (budget K p F) c,branch_length _ _ hc,?_⟩
    simp [branchTest,branch_roundtrip _ _ hc,ha]

#print axioms branch_length
#print axioms unary_prefix
#print axioms branch_prefix
#print axioms branch_payload
#print axioms branch_roundtrip
#print axioms branch_sound
#print axioms branch_iff
end ATG.PaperII.FixedMachine2734
