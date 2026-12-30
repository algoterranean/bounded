import PrefixHistory
namespace ATG.PaperII.BatchPrefixRuntime
open PaperI.Native Loader

/-- One seed-dependent internal degree, chosen before the query, pays
for the source algorithm's fixed-degree running time on the combined
seed and query, even when the actual query is very short. -/
def degree (x : Bits) (d : Nat) := (x.length+2)*d

theorem additive_base_power (m n : Nat) : m+n+3 ≤ (n+2)^(m+2) := by
  induction m with
  | zero =>
    simp [Nat.pow_two]
    have h:=Nat.mul_le_mul_left (n+2) (show 2≤n+2 by omega)
    omega
  | succ m ih =>
    rw [show m+1+2=(m+2)+1 by omega,Nat.pow_succ]
    have h:=Nat.mul_le_mul_left ((n+2)^(m+2)) (show 2≤n+2 by omega)
    omega

theorem clock_bound (x F : Bits) (d : Nat) :
    ((full x F).length+2)^d ≤ (F.length+2)^(degree x d) := by
  rw [full_length,degree,Nat.pow_mul]
  apply Nat.pow_le_pow_left
  have h:=additive_base_power x.length F.length
  unfold K
  have he : x.length+1+F.length+2=x.length+F.length+3:=by omega
  rw [he]
  exact h

theorem terminal_state_exact (C : Code) (x F : Bits) (T : Nat) (Z : List Config)
    (hz:firstTerminalRows .decision C (full x F) T Z) :
    ((Z.map (embed C x)).getD T (initial .decision (some (code C x)) T)).state =
      if (Z.getD T (initial .decision (some C) T)).state=C.q then (code C x).q else (code C x).q+1 := by
  have hi : T<Z.length := by rw [hz.1.1];omega
  have hh : ((Z.map (embed C x)).getD T (initial .decision (some (code C x)) T))=
    embed C x (Z.getD T (initial .decision (some C) T)) := by
    simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi]
  rw [hh]
  rcases hz.2.2.2 with hy|hn
  · rw [if_pos hy];exact terminal_yes _ _ _ hy
  · have hne : (Z.getD T (initial .decision (some C) T)).state≠C.q:=by omega
    rw [if_neg hne]; exact terminal_no _ _ _ hn

/-- Source Term yields literal same-history specialized Term, with
an enlarged internal degree selected independently of the query. -/
theorem term_sim (C : Code) (x F : Bits) (d T : Nat) (Z : List Config)
    (hc:Legal .decision C) (ht:∃ W,Term C (full x F) d T Z W) :
    ∃ W,Term (code C x) F (degree x d) T (Z.map (embed C x)) W := by
  obtain ⟨hd,hz,hb⟩:=(term_clock_exact _ _ _ _ _).mp ht
  apply (term_clock_exact _ _ _ _ _).mpr
  exact ⟨Nat.mul_pos (by omega) hd,first_terminal_sim C x F T Z hc hz,
    Nat.le_trans hb (clock_bound x F d)⟩

/-- Exact historical packed records and clock, no semantic annotation. -/
theorem packed_sim (C : Code) (x F : Bits) (d T : Nat) (Z : List Config)
    (hc:Legal .decision C) (ht:∃ W,Term C (full x F) d T Z W) :
    let D := code C x
    let Y := Z.map (embed C x)
    ∃ W record clock, Term D F (degree x d) T Y W ∧
      checkPackedTrace .decision (markedCode .decision D) (mark F) T record=true ∧
      checkPackedClock (F.length+2) T (degree x d) clock=true ∧
      (Y.getD T (initial .decision (some D) T)).state =
        if (Z.getD T (initial .decision (some C) T)).state=C.q then D.q else D.q+1 := by
  dsimp only
  obtain ⟨W,hW⟩:=term_sim _ _ _ _ _ _ hc ht
  have hp := serialize_exact _ _ (code_legal C x hc)
  have hz := (checkRows_exact _ _ _ _ _).mpr hW.2.1.1
  have hrec := checked_packed_roundtrip_valid hp hz
  have htpos:=hW.2.1.2.1
  have hb := (term_clock_exact _ _ _ _ _).mp ⟨W,hW⟩
  obtain ⟨clock,hclock⟩:=packedClock_exists (by omega : 1≤F.length+2) (by omega : 1≤T) hb.2.2
  obtain ⟨old,hOld⟩:=ht
  exact ⟨W,_,clock,hW,hrec,hclock,terminal_state_exact _ _ _ _ _ hOld.2.1⟩

/-- One represented degree, independent even of the exterior degree
of the selected fixed finite stage. On every sufficiently large seed
it dominates any particular exterior stage time bound. -/
def commonDegree (x : Bits) := (x.length+2)^2

theorem common_degree_bound (x F : Bits) (d : Nat) (hd:d≤x.length+2) :
    ((full x F).length+2)^d ≤ (F.length+2)^(commonDegree x) := by
  refine Nat.le_trans (clock_bound x F d) ?_
  apply Nat.pow_le_pow_right (by omega : 0<F.length+2)
  unfold commonDegree degree
  rw [Nat.pow_two]
  exact Nat.mul_le_mul_left _ hd

theorem common_term_sim (C : Code) (x F : Bits) (d T : Nat) (Z : List Config)
    (hc:Legal .decision C) (hd:d≤x.length+2) (ht:∃ W,Term C (full x F) d T Z W) :
    ∃ W,Term (code C x) F (commonDegree x) T (Z.map (embed C x)) W := by
  obtain ⟨_,hz,hb⟩:=(term_clock_exact _ _ _ _ _).mp ht
  apply (term_clock_exact _ _ _ _ _).mpr
  exact ⟨Nat.pow_pos (by omega),first_terminal_sim C x F T Z hc hz,
    Nat.le_trans hb (common_degree_bound x F d hd)⟩

#print axioms common_degree_bound
#print axioms common_term_sim
#print axioms additive_base_power
#print axioms clock_bound
#print axioms terminal_state_exact
#print axioms term_sim
#print axioms packed_sim
end ATG.PaperII.BatchPrefixRuntime
