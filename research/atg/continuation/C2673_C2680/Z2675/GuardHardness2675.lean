import Std

namespace GuardHardness2675

/-- Local finite-game kernel. Proof-system soundness and object compiler
transport are external prerequisites, never inferred from this type. -/
structure Transcript (A B Q : Type) where
  anchor : A
  earlier : List B
  guardProof : Q

def Reach {A B : Type} (bad : A→List B→B→Prop) (a : A) : List B→Prop
  | [] => True
  | b::bs => Reach bad a bs ∧ bad a bs b

def Cert {A B F Q : Type} (bad : A→List B→B→Prop)
    (proposal : A→List B→F) (guard : A→Q→Prop)
    (j : Nat) (f : F) (c : Transcript A B Q) : Prop :=
  c.earlier.length=j ∧ Reach bad c.anchor c.earlier ∧
  guard c.anchor c.guardProof ∧ proposal c.anchor c.earlier=f

/-- A short proof of the literal no-prefix guard, checked in an actual
accepted transcript, precludes any short proof of the final row. -/
theorem guard_certificate_sound {A B F P Q : Type}
    (bad : A→List B→B→Prop) (proposal : A→List B→F)
    (guard : A→Q→Prop) (short : F→P→Prop) (j : Nat)
    (guardSound : ∀ a q,guard a q→∀ bs,bs.length=j+1→¬Reach bad a bs)
    (appendProof : ∀ a bs p,short (proposal a bs) p→∃ b,bad a bs b)
    (f : F) (c : Transcript A B Q)
    (hc : Cert bad proposal guard j f c) :
    ∀ p, ¬short f p := by
  intro p hp
  obtain ⟨hlen,hreach,hq,heq⟩ := hc
  have hp' : short (proposal c.anchor c.earlier) p := heq ▸ hp
  obtain ⟨b,hb⟩ := appendProof c.anchor c.earlier p hp'
  exact guardSound c.anchor c.guardProof hq (b::c.earlier) (by simp [hlen]) ⟨hreach,hb⟩

theorem guard_certificate_cofinal {A B F Q : Type}
    (bad : A→List B→B→Prop) (proposal : A→List B→F)
    (guard : A→Q→Prop) (size : A→Nat) (flen : F→Nat)
    (j : Nat)
    (inf : ∀ N,∃ a bs q, N≤size a ∧ bs.length=j ∧
      Reach bad a bs ∧ guard a q)
    (large : ∀ a bs,bs.length=j→Reach bad a bs→
      size a≤flen (proposal a bs)) :
    ∀ N,∃ f c, N≤flen f ∧ Cert bad proposal guard j f c := by
  intro N
  obtain ⟨a,bs,q,hn,hlen,hr,hq⟩ := inf N
  exact ⟨proposal a bs,⟨a,bs,q⟩,Nat.le_trans hn (large a bs hlen hr),
    hlen,hr,hq,rfl⟩

/-- Exact list completeness makes a failed finite paid query a sound
absence certificate. No solver for arbitrary NP predicate is asserted. -/
theorem roster_absence {B : Type} (bad : B→Prop) (roster : List B)
    (complete : (∃ b,bad b)→∃ b,b∈roster∧bad b)
    (empty : ∀ b∈roster,¬bad b) : ∀ b,¬bad b := by
  intro b hb
  obtain ⟨b',hm,hb'⟩ := complete ⟨b,hb⟩
  exact empty b' hm hb'

theorem roster_hard_certificate {A B F P : Type}
    (bad : A→List B→B→Prop) (proposal : A→List B→F)
    (short : F→P→Prop) (a : A) (bs : List B)
    (roster : List B)
    (complete : (∃ b,bad a bs b)→∃ b,b∈roster∧bad a bs b)
    (empty : ∀ b∈roster,¬bad a bs b)
    (proofReply : ∀ p,short (proposal a bs) p→∃ b,bad a bs b) :
    ∀ p,¬short (proposal a bs) p := by
  intro p hp
  obtain ⟨b,hb⟩ := proofReply p hp
  exact roster_absence (bad a bs) roster complete empty b hb

/-- A verified complete compressed reply roster is just as powerful
as explicit roster completeness, if T actually proves this implication. -/
theorem decoder_roster_complete {D B : Type} (seeds : List D) (decode : D→B)
    (bad : B→Prop)
    (compressed : (∃ b,bad b)→∃ d,d∈seeds∧bad (decode d)) :
    (∃ b,bad b)→∃ b,b∈seeds.map decode∧bad b := by
  intro h
  obtain ⟨d,hm,hb⟩ := compressed h
  exact ⟨decode d,List.mem_map.mpr ⟨d,hm,rfl⟩,hb⟩

/-- Any bounded strategy with no accepting terminal transcript admits
a reachable prefix with no extension, in ordinary finite logic. -/
theorem reachable_failure {A B : Type} (bad : A→List B→B→Prop)
    (a : A) (r : Nat)
    (noFull : ∀ bs,bs.length=r→¬Reach bad a bs) :
    ∃ bs,bs.length<r∧Reach bad a bs∧∀ b,¬bad a bs b := by
  classical
  induction r with
  | zero => exact False.elim (noFull [] rfl trivial)
  | succ r ih =>
    by_cases h : ∃ bs,bs.length=r∧Reach bad a bs
    · obtain ⟨bs,hlen,hr⟩ := h
      refine ⟨bs,by omega,hr,?_⟩
      intro b hb
      exact noFull (b::bs) (by simp [hlen]) ⟨hr,hb⟩
    · have h' : ∀ bs,bs.length=r→¬Reach bad a bs := by
        intro bs hlen hr
        exact h ⟨bs,hlen,hr⟩
      obtain ⟨bs,hlen,hr,hbad⟩ := ih h'
      exact ⟨bs,by omega,hr,hbad⟩

#print axioms guard_certificate_sound
#print axioms guard_certificate_cofinal
#print axioms roster_absence
#print axioms roster_hard_certificate
#print axioms decoder_roster_complete
#print axioms reachable_failure
end GuardHardness2675
