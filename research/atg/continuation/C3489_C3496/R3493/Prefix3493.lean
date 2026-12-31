import Signed3477
namespace ATG.R3493
open ATG.PaperII ATG.R3477

-- Real finite transcript checker: candidate depends on exact previous
-- packet list. The packet verifier is actual historical signed Val/ER.
def accepted (cap:Nat)(F p:Word):Bool:=
 p.length ≤ cap && (signCheck F p).isSome

def prefixOK (candidate:List Word→Word)(cap:Nat):List Word→Bool
 | []=>true
 | p::ps=>prefixOK candidate cap ps && accepted cap (candidate ps.reverse) p

-- Stored reversed: newest packet first. Extension is one literal
-- check, not recursing on a changed interpretation of previous fields.
theorem extend_prefix (candidate:List Word→Word)(cap:Nat)(ps:List Word)(p:Word):
 prefixOK candidate cap (p::ps)=
  (prefixOK candidate cap ps && accepted cap (candidate ps.reverse) p):=rfl

def Reach (candidate:List Word→Word)(cap j:Nat):Prop:=
 ∃ps:List Word,ps.length=j∧prefixOK candidate cap ps=true

theorem reach_zero (candidate:List Word→Word)(cap:Nat):Reach candidate cap 0:=
 ⟨[],rfl,rfl⟩

theorem reach_down {candidate cap j}(h:Reach candidate cap (j+1)):Reach candidate cap j:=by
 obtain ⟨ps,hl,hp⟩:=h
 cases ps with
 | nil=>simp at hl
 | cons p qs=>
   exact ⟨qs,by simpa using hl,(Bool.and_eq_true_iff.mp hp).1⟩

theorem reach_mono {candidate cap a b}(h:a≤b)(hr:Reach candidate cap b):Reach candidate cap a:=by
 induction b with
 | zero=>
   have he:a=0:=by omega
   rw [he]
   exact hr
 | succ b ih=>
   by_cases he:a=b+1
   · simpa [he] using hr
   · exact ih (by omega) (reach_down hr)

theorem max_prefix_blocks {candidate cap j ps}
 (hl:List.length ps=j)(hp:prefixOK candidate cap ps=true)
 (hno:¬Reach candidate cap (j+1)):
 ∀p,accepted cap (candidate ps.reverse) p=false:=by
 intro p
 cases ha:accepted cap (candidate ps.reverse) p with
 | false=>rfl
 | true=>
   exfalso
   exact hno ⟨p::ps,by simp [hl],by simp [prefixOK,hp,ha]⟩

-- A proof of the no-longer-prefix proposition transports any alleged
-- original witness or refutation to a contradictory immediate append.
theorem max_excludes_actual_val {candidate cap j ps w}
 (hl:List.length ps=j)(hp:prefixOK candidate cap ps=true)
 (hno:¬Reach candidate cap (j+1))(hw:(true::w).length≤cap):
 RawParser.verify (candidate ps.reverse) w=false:=by
 cases hv:RawParser.verify (candidate ps.reverse) w with
 | false=>rfl
 | true=>
   have h:=max_prefix_blocks hl hp hno (true::w)
   simp [accepted,signCheck,hv] at h
   simp only [List.length_cons] at hw
   omega

theorem max_excludes_actual_er {candidate cap j ps proof}
 (hl:List.length ps=j)(hp:prefixOK candidate cap ps=true)
 (hno:¬Reach candidate cap (j+1))(hw:(false::proof).length≤cap):
 histER (candidate ps.reverse) proof=false:=by
 cases hv:histER (candidate ps.reverse) proof with
 | false=>rfl
 | true=>
   have h:=max_prefix_blocks hl hp hno (false::proof)
   simp [accepted,signCheck,hv] at h
   simp only [List.length_cons] at hw
   omega

-- Abstract finite bracket step behind binary search. No completeness
-- of a supplied NP oracle is asserted by this elementary arithmetic.
theorem bracket_step (R:Nat→Prop)(lo mid hi:Nat)
 (hl:lo<mid)(hh:mid<hi)(hL:R lo)(hH:¬R hi):
 (R mid→R mid∧¬R hi∧hi-mid<hi-lo) ∧
 (¬R mid→R lo∧¬R mid∧mid-lo<hi-lo):=by
 constructor <;> intro h
 · exact ⟨h,hH,by omega⟩
 · exact ⟨hL,h,by omega⟩

theorem adjacent_max (R:Nat→Prop)(j:Nat)
 (mono:∀a b,a≤b→R b→R a)(h:¬R (j+1)):
 ∀i,j<i→¬R i:=by
 intro i hi hR
 exact h (mono _ _ (by omega) hR)

#print axioms extend_prefix
#print axioms reach_zero
#print axioms reach_down
#print axioms reach_mono
#print axioms max_prefix_blocks
#print axioms max_excludes_actual_val
#print axioms max_excludes_actual_er
#print axioms bracket_step
#print axioms adjacent_max
end ATG.R3493
