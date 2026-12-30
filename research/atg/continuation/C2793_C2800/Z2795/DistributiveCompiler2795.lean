import NativeLattice2795
namespace Z2795
open ATG.PaperII

-- Explicit proof translators with physical paired/tagged certificates.
def distForward (z:Word):Word:=
  match unpairProof z with
  | some (p,false::q)=>false::pairProof p q
  | some (p,true::r)=>true::pairProof p r
  | _=>[]
def distBackward (z:Word):Word:=
  match z with
  | []=>[]
  | b::z=>match unpairProof z with
    | some (p,q)=>pairProof p (b::q)
    | none=>[]

theorem dist_forward_correct (P Q R:Checker)(f z:Word)
    (h:meetChecker P (joinChecker Q R) f z=true):
    joinChecker (meetChecker P Q) (meetChecker P R) f (distForward z)=true:=by
  cases hpair:unpairProof z with
  | none=>simp [meetChecker,hpair] at h
  | some pq=>
    rcases pq with ⟨p,q⟩
    cases q with
    | nil=>simp [meetChecker,joinChecker,hpair] at h
    | cons b q=>cases b <;>
      simpa [distForward,hpair,meetChecker,joinChecker,pair_roundtrip] using h

theorem dist_backward_correct (P Q R:Checker)(f z:Word)
    (h:joinChecker (meetChecker P Q) (meetChecker P R) f z=true):
    meetChecker P (joinChecker Q R) f (distBackward z)=true:=by
  cases z with
  | nil=>simp [joinChecker] at h
  | cons b z=>
    cases hpair:unpairProof z with
    | none=>cases b <;> simp [joinChecker,meetChecker,hpair] at h
    | some pq=>
      rcases pq with ⟨p,q⟩
      cases b <;>
        simpa [distBackward,hpair,meetChecker,joinChecker,pair_roundtrip] using h

#print axioms dist_forward_correct
#print axioms dist_backward_correct
end Z2795
