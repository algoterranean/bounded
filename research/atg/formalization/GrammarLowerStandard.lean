import GrammarPumping
import GrammarBounded

/-! Standard truth of the ordinary decoded grammar lower statements
with complete CYK arrays. The remaining literal bounded decoder
correspondence is not assumed. -/
namespace ATG.GrammarLowerStandard
open ATG.GrammarRecords ATG.GrammarPumping ATG.GrammarCYK ATG.GrammarCut
open ATG.PowerGrammarHorizon ATG.TwoSorted
open ATG.NonstandardStrings ATG.CanonicalStrings

theorem decodeRule_valid (q : Nat) (w : List Bool) (r : Rule)
    (h : decodeRule q w=some r) : ValidRule q r := by
  dsimp only [decodeRule] at h
  split at h
  · contradiction
  · split at h
    · split at h
      · rename_i hr
        injection h with he
        subst r
        exact ⟨hr.1,hr.2.1,hr.2.2.1⟩
      · contradiction
    · split at h
      · rename_i hr
        injection h with he
        subst r
        exact hr.1
      · contradiction

theorem decodeRows_valid (q m : Nat) (w : List Bool) (rules : List Rule)
    (h : decodeRows q m w=some rules) :
    ∀ r∈rules,ValidRule q r := by
  induction m generalizing w rules with
  | zero =>
    simp only [decodeRows] at h
    split at h
    · simp_all
    · contradiction
  | succ k ih =>
    simp only [decodeRows] at h
    cases he : decodeRule q (w.take (ruleWidth q)) with
    | none => simp [he] at h
    | some r =>
      cases ht : decodeRows q k (w.drop (ruleWidth q)) with
      | none => simp [he,ht] at h
      | some rs =>
        simp [he,ht] at h
        subst rules
        intro x hx
        rcases List.mem_cons.mp hx with rfl|hx
        · exact decodeRule_valid q _ _ he
        · exact ih _ _ ht x hx

theorem decodeGrammar_valid (G : List Bool) (q : Nat) (eps : Bool)
    (rules : List Rule) (h : decodeGrammar G = some (q,eps,rules)) :
    0<q ∧ ∀ r∈rules,ValidRule q r := by
  unfold decodeGrammar at h
  cases hh : readHeader G with
  | none => simp [hh] at h
  | some p =>
    obtain ⟨z,w⟩ := p
    simp only [hh] at h
    change (if z=0 then none else
      w.head? >>= fun b =>
      if (w.drop 1).getLast? ≠ some true then none else
      decodeRows z ((w.drop 1).dropLast.length / ruleWidth z) (w.drop 1).dropLast >>= fun rs =>
        if b && !(rs.all noStartRhs) then none else some (z,b,rs)) = some (q,eps,rules) at h
    split at h
    · contradiction
    · rename_i hz
      cases he : w.head? with
      | none => simp [he] at h
      | some b =>
        simp only [he,Option.bind_some] at h
        split at h
        · contradiction
        · cases hr : decodeRows z ((w.drop 1).dropLast.length / ruleWidth z)
              (w.drop 1).dropLast with
          | none =>
            rw [hr] at h
            contradiction
          | some rs =>
            rw [hr] at h
            change (if b && !(rs.all noStartRhs) then none else some (z,b,rs)) =
              some (q,eps,rules) at h
            split at h
            · contradiction
            · simp only [pure,Option.some.injEq,Prod.mk.injEq] at h
              obtain ⟨rfl,rfl,rfl⟩ := h
              exact ⟨by omega,decodeRows_valid _ _ _ _ hr⟩

theorem append_marker (w : List Bool) :
    Canon (w++[true]) ∧
    (w++[true]).length=w.length+1 ∧ rawBit w.length (w++[true]) ∧
    (w++[true]).take w.length=w := by
  refine ⟨Or.inr (by simp),by simp,?_ ,?_⟩
  · unfold rawBit
    rw [List.getElem?_append_right (Nat.le_refl _)]
    simp
  · rw [List.take_append_of_le_length (Nat.le_refl _),List.take_length]

theorem marked_word_P2 (w : List Bool) :
    Eval stdModel (fun _=>w.length) (fun _=>w++[true]) P2Raw ↔
      ∃ k : Nat,w=List.replicate (2^k) false := by
  rw [P2Raw_standard]
  constructor
  · rintro ⟨hl,hm,⟨k,hk⟩,hz⟩
    have he := marked_zero_word w.length (w++[true]) hl hm hz
    have h := List.append_cancel_right he
    exact ⟨k,by rw [← hk]; exact h⟩
  · rintro ⟨k,rfl⟩
    have h := zero_marked_bits (2^k)
    simpa using (show ((List.replicate (2^k) false ++ [true]).length = 2^k+1) ∧
      rawBit (2^k) (List.replicate (2^k) false++[true]) ∧
      (∃ j : Nat,2^k=2^j) ∧
      (∀ i<2^k,¬rawBit i (List.replicate (2^k) false++[true])) from
      ⟨h.1,h.2.1,⟨k,rfl⟩,h.2.2⟩)

theorem decoded_CYK_error (G : List Bool) (q : Nat) (eps : Bool) (rules : List Rule)
    (hd : decodeGrammar G=some (q,eps,rules)) :
    ∃ n : Nat, ∃ F C : List Bool, 0<n ∧ Canon F ∧ Canon C ∧
      F.length=n+1 ∧ rawBit n F ∧ Check q n rules F C ∧
      ¬(bitAt C 0 0 n ↔ Eval stdModel (fun _=>n) (fun _=>F) P2Raw) := by
  obtain ⟨hq,hv⟩ := decodeGrammar_valid G q eps rules hd
  obtain ⟨w,hw,hbad⟩ := power_language_nonempty_error q rules hv
  let n := w.length
  let F := w++[true]
  let C := ATG.GrammarCYK.table q n rules F
  obtain ⟨hf,hl,hm,ht⟩ := append_marker w
  have hF : n≤F.length := by dsimp [n,F]; omega
  have hC : Check q n rules F C := ATG.GrammarCYK.table_check _ _ _ _ hF hv
  refine ⟨n,F,C,hw,hf,trim_canon _,hl,hm,hC,?_⟩
  rw [ATG.GrammarCYK.table_value q n rules F 0 0 n hq hw (Nat.le_refl _)]
  change ¬(Derive rules 0 (F.take n) ↔ Eval stdModel (fun _=>n) (fun _=>F) P2Raw)
  rw [ht,marked_word_P2]
  exact hbad

theorem decoded_CYK_no_agreement (G : List Bool) (q : Nat) (eps : Bool)
    (rules : List Rule) (hd : decodeGrammar G=some (q,eps,rules)) :
    ¬∀ n : Nat, ∀ F : List Bool, 0<n → F.length=n+1 → rawBit n F →
      ∃ C : List Bool, Check q n rules F C ∧
        (bitAt C 0 0 n ↔ Eval stdModel (fun _=>n) (fun _=>F) P2Raw) := by
  intro h
  obtain ⟨n,F,C,hn,hf,hc,hl,hm,hcheck,hbad⟩ := decoded_CYK_error G q eps rules hd
  obtain ⟨D,hD,hagree⟩ := h n F hn hl hm
  have hq := (decodeGrammar_valid G q eps rules hd).1
  have he := ATG.GrammarBounded.Check.unique hcheck hD 0 0 n hq hn (Nat.le_refl _)
  exact hbad (he.trans hagree)

#print axioms decodeRule_valid
#print axioms decodeRows_valid
#print axioms decodeGrammar_valid
#print axioms append_marker
#print axioms marked_word_P2
#print axioms decoded_CYK_error
#print axioms decoded_CYK_no_agreement
end ATG.GrammarLowerStandard
