import OriginalEq2561
import FinalSound2561
import RecordSound2561
import RawWidth2561
namespace EFNative2545

-- Exact original byte checker acceptance, without any semantic invariants
-- assumed from the client. Its own raw parser and record loop produce them.
theorem original_checkEF_sound {raw proof ans cs n}
    (hr : parseRaw raw=some (cs,n))
    (h : checkEF raw proof=some ans) (v : Nat→Bool) :
    ¬SatCNF v (cs.toList.map Array.toList) := by
  have hh := h
  rw [checkEF_factored] at hh
  exact factored_sound hr hh v

theorem checkEF_accepted_unsat {raw proof ans}
    (h : checkEF raw proof=some ans) :
    ∃ cs n, parseRaw raw=some (cs,n) ∧
      ∀ v : Nat→Bool, ¬SatCNF v (cs.toList.map Array.toList) := by
  cases hp:parseRaw raw with
  | none =>
    rw [checkEF_factored] at h
    unfold checkFactored at h
    split at h
    · contradiction
    · obtain ⟨ar,har,hh⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨r,hr,_⟩:=Option.bind_eq_some_iff.mp hh
      rw [hp] at hr
      contradiction
  | some csn =>
    obtain ⟨cs,n⟩:=csn
    exact ⟨cs,n,rfl,fun v=>original_checkEF_sound hp h v⟩

#print axioms original_checkEF_sound
#print axioms checkEF_accepted_unsat
end EFNative2545
