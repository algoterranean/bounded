import PNP.Intuitionistic.CNFEncoding

/-! Exact grammar of the repository's frozen arithmetic SAT source. All
names are already unary. The output uses the same index; no renumbering.
Reversing completed clauses/literals is only an internal accumulator
choice and preserves semantics. The first-occurrence check is retained. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems
open PNP.Intuitionistic.SATArithmetic
abbrev F := CNF.Formula
abbrev C := CNF.Clause

inductive Decoded : Nat → C → F → BitString → F → Prop
  | finish (s : Nat) (f : F) : Decoded s [] f [true,true] f
  | close {s : Nat} {c : C} {f g : F} {w : BitString} :
      Decoded s [] (c::f) w g →
      Decoded s c f (false::false::w) g
  | lit {s j : Nat} {p : Bool} {c : C} {f g : F} {w : BitString} :
      j ≤ s → Decoded (nextSeen j s) (⟨j,p⟩::c) f w g →
      Decoded s c f (VerifierToken.tag p ++ PrefixCode.encodeNat j ++ w) g

theorem clause_cons_bound {m : Nat} {l : CNF.Literal} {c : C} :
    PNP.Problems.CNF.Clause.Bounded m (l::c) ↔ l.index<m ∧ c.Bounded m := by
  simp only [CNF.Clause.Bounded,List.mem_cons]
  constructor
  · intro h
    exact ⟨h l (Or.inl rfl),fun a ha=>h a (Or.inr ha)⟩
  · rintro ⟨hl,hc⟩ a (rfl|ha)
    · exact hl
    · exact hc a ha

theorem formula_cons_bound {m : Nat} {c : C} {f : F} :
    PNP.Problems.CNF.Formula.Bounded m (c::f) ↔ c.Bounded m ∧ f.Bounded m := by
  simp only [CNF.Formula.Bounded,List.mem_cons]
  constructor
  · intro h
    exact ⟨h c (Or.inl rfl),fun a ha=>h a (Or.inr ha)⟩
  · rintro ⟨hc,hf⟩ a (rfl|ha)
    · exact hc
    · exact hf a ha

theorem decoded_back_bounds {s m : Nat} {c : C} {f g : F} {w : BitString}
    (h : Decoded s c f w g) (hg : g.Bounded m) : c.Bounded m ∧ f.Bounded m := by
  induction h with
  | finish => exact ⟨by simp [CNF.Clause.Bounded],hg⟩
  | close h ih=> exact formula_cons_bound.mp (ih hg).2
  | lit hj h ih=> exact ⟨(clause_cons_bound.mp (ih hg).1).2,(ih hg).2⟩

theorem decode_sound {s m a : Nat} {c : C} {f g : F} {w : BitString}
    (h : Decoded s c f w g) (hb : g.Bounded m)
    (he : g.eval (CNFEncoding.assignment m a)=true) :
    ParserSemantics.accepts m a s (c.eval (CNFEncoding.assignment m a))
      (f.eval (CNFEncoding.assignment m a)) (!c.isEmpty) w=true := by
  induction h with
  | finish =>
    simpa [ParserSemantics.finish,CNF.Clause.eval] using he
  | close h ih =>
    rw [ParserSemantics.endClause]
    simpa [CNF.Clause.eval,CNF.Formula.eval,Bool.and_comm] using ih hb he
  | @lit s j p c f g w hj h ih =>
    have hlt : j<m := (clause_cons_bound.mp (decoded_back_bounds h hb).1).1
    rw [ParserSemantics.literal] -- tag++index++tail
    simp only [hj,hlt,and_self,↓reduceIte]
    rw [CNFEncoding.next_flag m a _ ⟨j,p⟩]
    simpa [CNF.Clause.eval,Bool.or_comm] using ih hb he

theorem decode_complete (m a : Nat) (w : BitString) :
    ∀ s c f, c.Bounded m → f.Bounded m →
    ParserSemantics.accepts m a s (c.eval (CNFEncoding.assignment m a))
      (f.eval (CNFEncoding.assignment m a)) (!c.isEmpty) w=true →
    ∃ g, Decoded s c f w g ∧ g.Bounded m ∧ g.eval (CNFEncoding.assignment m a)=true := by
  induction hlen:w.length using Nat.strongRecOn generalizing w with
  | ind n ih =>
    intro s c f hc hf ha
    cases w with
    | nil => simp [ParserSemantics.empty] at ha
    | cons b rest =>
      cases rest with
      | nil => simp [ParserSemantics.single] at ha
      | cons b' rest =>
        have recur (p : Bool) (hh : b = !p ∧ b' = p) :
            ∃ g,Decoded s c f (b::b'::rest) g ∧ g.Bounded m ∧ g.eval (CNFEncoding.assignment m a)=true := by
          have hw : b::b'::rest=VerifierToken.tag p++rest := by
            rw [hh.1,hh.2]
            cases p <;> rfl
          rw [hw] at ha ⊢
          cases hp:PrefixCode.parseNat rest with
          | none =>
            rw [ParserSemantics.unterminated _ _ _ _ _ _ _ _ hp] at ha
            contradiction
          | some pair =>
            obtain ⟨j,tail⟩:=pair
            have hx:=PrefixCode.parseNat_reconstruct rest j tail hp
            rw [←hx,←List.append_assoc,ParserSemantics.literal] at ha
            split at ha
            next hguard =>
              rw [CNFEncoding.next_flag m a _ ⟨j,p⟩] at ha
              have hrec:tail.length<n := by
                have hh:=congrArg List.length hx
                simp at hlen hh
                omega
              obtain ⟨g,hg,hb,he⟩:=ih tail.length hrec tail rfl (nextSeen j s) (⟨j,p⟩::c) f
                (clause_cons_bound.mpr ⟨hguard.2,hc⟩) hf (by simpa [CNF.Clause.eval,Bool.or_comm] using ha)
              exact ⟨g,by rw [←hx,←List.append_assoc]; exact .lit hguard.1 hg,hb,he⟩
            next => contradiction
        cases b <;> cases b'
        · rw [ParserSemantics.endClause] at ha
          have hrec:rest.length<n := by simp at hlen;omega
          obtain ⟨g,hg,hb,he⟩:=ih rest.length hrec rest rfl s [] (c::f)
            (by simp [CNF.Clause.Bounded]) (formula_cons_bound.mpr ⟨hc,hf⟩)
            (by simpa [CNF.Formula.eval,CNF.Clause.eval,Bool.and_comm] using ha)
          exact ⟨g,.close hg,hb,he⟩
        · exact recur true (by decide)
        · exact recur false (by decide)
        · rw [ParserSemantics.finish] at ha
          simp only [Bool.not_not,Bool.and_eq_true] at ha
          have hc0:c=[] := List.isEmpty_iff.mp ha.1.1.1
          have hr:rest=[] := List.isEmpty_iff.mp ha.2
          subst c;subst rest
          exact ⟨f,.finish _ _,hf,ha.1.1.2⟩

#print axioms decoded_back_bounds
#print axioms decode_sound
#print axioms decode_complete
end PaperI.ConventionalDecode
