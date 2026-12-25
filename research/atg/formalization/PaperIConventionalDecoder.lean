import PaperIConventionalDecode

/-! Executable bounded source decoder for every binary word. Malformed
words return none; the first-occurrence unary index guard is retained.
Fuel counts token events, not hidden unbounded search. -/
namespace PaperI.ConventionalDecode
open PNP.Strings PNP.Problems
open PNP.Intuitionistic.SATArithmetic

def decodeFuel : Nat → Nat → C → F → BitString → Option F
  | 0,_,_,_,_ => none
  | k+1,s,c,f,false::false::rest => decodeFuel k s [] (c::f) rest
  | _+1,_,c,f,[true,true] => if c.isEmpty then some f else none
  | k+1,s,c,f,false::true::rest =>
      match PrefixCode.parseNat rest with
      | none => none
      | some (j,w) => if j≤s then decodeFuel k (nextSeen j s) (⟨j,true⟩::c) f w else none
  | k+1,s,c,f,true::false::rest =>
      match PrefixCode.parseNat rest with
      | none => none
      | some (j,w) => if j≤s then decodeFuel k (nextSeen j s) (⟨j,false⟩::c) f w else none
  | _,_,_,_,_ => none

def decode (w : BitString) : Option F := decodeFuel w.length 0 [] [] w

theorem decoded_exec {s : Nat} {c : C} {f g : F} {w : BitString}
    (h:Decoded s c f w g) : ∀ k, w.length≤k → decodeFuel k s c f w=some g := by
  induction h with
  | finish s f =>
    intro k hk
    cases k with
    | zero=>simp at hk
    | succ k=>rfl
  | close h ih =>
    intro k hk
    cases k with
    | zero=>simp at hk
    | succ k=>rw [decodeFuel];apply ih; simp at hk;omega
  | @lit s j p c f g w hj h ih =>
    intro k hk
    cases k with
    | zero=>simp [VerifierToken.tag] at hk
    | succ k =>
      have hw:w.length≤k := by
        cases p <;> simp [VerifierToken.tag] at hk <;> omega
      cases p <;> simp [VerifierToken.tag,decodeFuel,PrefixCode.parseNat_encodeNat,hj,ih k hw]

theorem exec_decoded (k s : Nat) (c : C) (f : F) (w : BitString) (g : F)
    (h:decodeFuel k s c f w=some g) : Decoded s c f w g := by
  induction k generalizing s c f w with
  | zero=>simp [decodeFuel] at h
  | succ k ih =>
    cases w with
    | nil=>simp [decodeFuel] at h
    | cons b w =>
      cases w with
      | nil=>cases b <;> simp [decodeFuel] at h
      | cons b' rest =>
        have hlit (p : Bool) (hh : b= !p ∧ b'=p) :
            Decoded s c f (b::b'::rest) g := by
          rw [hh.1,hh.2] at h ⊢
          cases hp:PrefixCode.parseNat rest with
          | none=>cases p <;> simp [decodeFuel,hp] at h
          | some pair=>
            obtain ⟨j,tail⟩:=pair
            have hr:=PrefixCode.parseNat_reconstruct rest j tail hp
            have hres : j≤s ∧ decodeFuel k (nextSeen j s) (⟨j,p⟩::c) f tail=some g := by
              cases p <;> simp [decodeFuel,hp] at h <;> exact h
            have hdec:=Decoded.lit hres.1 (ih _ _ _ _ hres.2)
            rw [List.append_assoc,hr] at hdec
            cases p <;> exact hdec
        cases b <;> cases b'
        · exact .close (ih _ _ _ _ (by simpa [decodeFuel] using h))
        · exact hlit true (by decide)
        · exact hlit false (by decide)
        · cases rest with
          | nil =>
            simp [decodeFuel] at h
            obtain ⟨hc,hf⟩:=h
            subst c;subst g;exact .finish _ _
          | cons a tail=>simp [decodeFuel] at h

theorem decode_exact (w : BitString) (g : F) : decode w=some g ↔ Decoded 0 [] [] w g :=
  ⟨exec_decoded _ _ _ _ _ _,fun h=>decoded_exec h _ (Nat.le_refl _)⟩

#print axioms decoded_exec
#print axioms exec_decoded
#print axioms decode_exact
end PaperI.ConventionalDecode
