import PHPNative2787
import ProfileCompact2795

namespace Z2795
open ATG.PaperII
abbrev Checker:=Word→Word→Bool

-- Unary length-delimited physical pair, polynomial in certificate length.
def pairProof (p q:Word):Word:=List.replicate p.length false ++ true::(p++q)
def unpairAux : Nat → Word → Option (Word×Word)
  | _,[]=>none
  | k,false::w=>unpairAux (k+1) w
  | k,true::w=>if k≤w.length then some (w.take k,w.drop k) else none
def unpairProof (z:Word):Option (Word×Word):=unpairAux 0 z

theorem unpair_prefix (r k:Nat)(w:Word):
    unpairAux k (List.replicate r false ++ true::w)=
      if k+r≤w.length then some (w.take (k+r),w.drop (k+r)) else none:=by
  induction r generalizing k with
  | zero=>rfl
  | succ r ih=>
    simp only [List.replicate_succ,List.cons_append,unpairAux]
    rw [ih]
    rw [show k+1+r=k+(r+1) by omega]

theorem pair_roundtrip (p q:Word):unpairProof (pairProof p q)=some (p,q):=by
  simp [pairProof,unpairProof,unpair_prefix,List.take_append,List.drop_append]

theorem pair_length (p q:Word):
    (pairProof p q).length=2*p.length+q.length+1:=by
  simp [pairProof];omega

def meetChecker (P Q:Checker)(f z:Word):Bool:=
  match unpairProof z with
  | none=>false
  | some (p,q)=>P f p && Q f q
def joinChecker (P Q:Checker)(f z:Word):Bool:=
  match z with
  | []=>false
  | false::p=>P f p
  | true::q=>Q f q

def Accepted (P:Checker)(f:Word):Prop:=∃ z,P f z=true

theorem meet_correct (P Q:Checker)(f p q:Word):
    meetChecker P Q f (pairProof p q)=(P f p && Q f q):=by
  simp [meetChecker,pair_roundtrip]

theorem meet_accepts (P Q:Checker)(f:Word):
    Accepted (meetChecker P Q) f ↔ Accepted P f∧Accepted Q f:=by
  constructor
  · rintro ⟨z,hz⟩
    unfold meetChecker at hz
    split at hz
    · contradiction
    · rename_i p q h
      simp only [Bool.and_eq_true] at hz
      exact ⟨⟨p,hz.1⟩,⟨q,hz.2⟩⟩
  · rintro ⟨⟨p,hp⟩,⟨q,hq⟩⟩
    exact ⟨pairProof p q,by simp [meet_correct,hp,hq]⟩

theorem join_accepts (P Q:Checker)(f:Word):
    Accepted (joinChecker P Q) f ↔ Accepted P f∨Accepted Q f:=by
  constructor
  · rintro ⟨z,hz⟩
    cases z with
    | nil=>simp [joinChecker] at hz
    | cons b z=>cases b with
      | false=>exact Or.inl ⟨z,hz⟩
      | true=>exact Or.inr ⟨z,hz⟩
  · rintro (⟨p,hp⟩|⟨q,hq⟩)
    · exact ⟨false::p,hp⟩
    · exact ⟨true::q,hq⟩

def Sound (P:Checker):Prop:=∀f z,P f z=true→∀a,RawParser.verify f a=false
def Complete (P:Checker):Prop:=∀f,(∃ c,RawParser.parse f=some c)→
  (∀a,RawParser.verify f a=false)→Accepted P f

theorem meet_sound (P Q:Checker)(hP:Sound P):Sound (meetChecker P Q):=by
  intro f z h
  exact hP f _ ((meet_accepts P Q f).mp ⟨z,h⟩).1.choose_spec
theorem join_sound (P Q:Checker)(hP:Sound P)(hQ:Sound Q):Sound (joinChecker P Q):=by
  intro f z h
  rcases (join_accepts P Q f).mp ⟨z,h⟩ with ⟨p,hp⟩|⟨q,hq⟩
  · exact hP f p hp
  · exact hQ f q hq
theorem meet_complete (P Q:Checker)(hP:Complete P)(hQ:Complete Q):Complete (meetChecker P Q):=by
  intro f hf h
  exact (meet_accepts P Q f).mpr ⟨hP f hf h,hQ f hf h⟩
theorem join_complete (P Q:Checker)(hP:Complete P):Complete (joinChecker P Q):=by
  intro f hf h
  exact (join_accepts P Q f).mpr (Or.inl (hP f hf h))

-- The pointwise domain operations are the lattice operations directly,
-- not a relation based only on proof lengths.
theorem domain_distrib (P Q R:Checker)(f:Word):
    Accepted (meetChecker P (joinChecker Q R)) f ↔
      Accepted (joinChecker (meetChecker P Q) (meetChecker P R)) f :=by
  simp only [meet_accepts,join_accepts]
  exact and_or_left

#print axioms pair_roundtrip
#print axioms pair_length
#print axioms meet_correct
#print axioms meet_accepts
#print axioms join_accepts
#print axioms meet_sound
#print axioms join_sound
#print axioms meet_complete
#print axioms join_complete
#print axioms domain_distrib
end Z2795
