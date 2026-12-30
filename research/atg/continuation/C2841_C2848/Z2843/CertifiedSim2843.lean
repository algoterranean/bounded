import GuardReflection2843
namespace Z2843
open ATG.PaperII

def Transfers (P Q:Checker)(tr:Word→Word→Word):Prop:=
  ∀F z,P F z=true→Q F (tr F z)=true

theorem transfer_sound (P Q:Checker)(tr:Word→Word→Word)
    (hq:Sound Q)(ht:Transfers P Q tr):Sound P:=by
  intro F z hp a
  exact hq F (tr F z) (ht F z hp) a

theorem guard_tail_iff (P:Checker)(R:Word→Bool)(hp:Sound P):
    Transfers (guard P R) P (fun _ z=>z.tail) ↔ ∀w,R w=true:=by
  constructor
  · intro h
    exact ((guard_sound_iff P R).mp (transfer_sound _ _ _ hp h)).2
  · intro hr F z hz
    exact (guard_reverse P R hr F z hz).1

-- Stronger: even an arbitrary candidate translator to ANY sound Q can
-- only exist if the guard is universally true. The reverse composes the
-- one-bit tail decoding with a known translator for base P.
theorem guard_transfer_iff (P Q:Checker)(R:Word→Bool)(hq:Sound Q)
    (base:Word→Word→Word)(hb:Transfers P Q base):
    (∃tr,Transfers (guard P R) Q tr)↔∀w,R w=true:=by
  constructor
  · rintro ⟨tr,ht⟩
    exact ((guard_sound_iff P R).mp (transfer_sound _ _ _ hq ht)).2
  · intro hr
    refine ⟨fun F z=>base F z.tail,?_⟩
    intro F z hz
    exact hb F z.tail (guard_reverse _ _ hr _ _ hz).1

-- No proof-length gap alone can certify universal reflection: every
-- guarded verifier has exactly the same witness lengths (plus one) as
-- its base on all standard inputs with true guard.
theorem guard_size_transfer (P Q:Checker)(R:Word→Bool)(hr:∀w,R w=true)
    (h:∀F z,P F z=true→∃w,Q F w=true∧w.length≤z.length):
    ∀F z,guard P R F z=true→∃w,Q F w=true∧w.length+1≤z.length:=by
  intro F z hz
  obtain ⟨p,rfl,hp⟩:=(guard_extensional P R hr F z).mp hz
  obtain ⟨w,hw,hlen⟩:=h F p hp
  exact ⟨w,hw,by simp;omega⟩

-- General semantic theorem for a fixed SAT search symbol g. The proof
-- predicate accepts exactly the actual failed supplied g(F) output.
def SearchCorrect (g:Word→Word):Prop:=
  ∀F a,RawParser.verify F a=true→RawParser.verify F (g F)=true
def failedSearch (g:Word→Word)(F z:Word):Bool:=
  (z==g F) && !(RawParser.verify F z)
theorem failed_search_sound_iff (g:Word→Word):
    Sound (failedSearch g)↔SearchCorrect g:=by
  constructor
  · intro hs F a ha
    cases hg:RawParser.verify F (g F) with
    | true => rfl
    | false=>
      have hp:failedSearch g F (g F)=true:=by simp [failedSearch,hg]
      rw [hs F _ hp a] at ha
      contradiction
  · intro hg F z hz a
    simp only [failedSearch,Bool.and_eq_true,beq_iff_eq,Bool.not_eq_true] at hz
    cases ha:RawParser.verify F a with
    | false=>rfl
    | true=>
      have hb:=hg F a ha
      rw [hz.1,hb] at hz
      simp at hz

theorem failed_search_complete (g:Word→Word):Complete (failedSearch g):=by
  intro F hf hn
  exact ⟨g F,by simp [failedSearch,hn]⟩

theorem failed_search_length (g:Word→Word)(bound:Nat→Nat)
    (h:∀F,(g F).length≤bound F.length)(F:Word)
    (hn:∀z,RawParser.verify F z=false):
    ∃z,z.length≤bound F.length∧failedSearch g F z=true:=
  ⟨g F,h F,by simp [failedSearch,hn]⟩

#print axioms transfer_sound
#print axioms guard_tail_iff
#print axioms guard_transfer_iff
#print axioms guard_size_transfer
#print axioms failed_search_sound_iff
#print axioms failed_search_complete
#print axioms failed_search_length
end Z2843
