import PaperIVPhysicalMultiwordShortMany1093
import PaperIVCoordinateRawParser1088
namespace ATG.PaperIVPhysical1093
open PNP.TM ATG.PaperIVPhysical1090 ATG.PaperIVPhysical1091 ATG.PaperIVPhysical1092
open ATG.PaperIVCoordinate1088

theorem rows_of_length (k n : Nat) (raw : List Bool) (h:raw.length=n*k) :
    ∃ rows : List (List Bool),rows.length=n ∧ (∀ w∈rows,w.length=k) ∧ rows.flatMap id=raw := by
  induction n generalizing raw with
  | zero =>
    have hn:raw=[] := by simpa using h
    subst raw
    exact ⟨[],rfl,by simp,rfl⟩
  | succ n ih =>
    have hk:k≤raw.length := by rw [h,Nat.add_mul,Nat.one_mul]; omega
    have ht:(raw.take k).length=k := by simp [Nat.min_eq_left hk]
    have hd:(raw.drop k).length=n*k := by rw [List.length_drop,h,Nat.add_mul,Nat.one_mul]; omega
    obtain ⟨rows,hl,hw,he⟩ := ih (raw.drop k) hd
    refine ⟨raw.take k::rows,by simp [hl],?_,by simp [he]⟩
    intro w hm
    rcases List.mem_cons.mp hm with rfl|hm
    · exact ht
    · exact hw w hm

def parserClock (n k : Nat) := 100*(parserSize n k+1)^3

theorem parser_clock_halt (L : List Symbol) (n k : Nat) (raw : List Bool)
    (s : Nat) (hs:s≤parserClock n k) (h : HaltState)
    (hh:(steps rowLoop (rowStart L n 0 k [] raw) s).state=.halted h) :
    (steps rowLoop (rowStart L n 0 k [] raw) (parserClock n k)).state=.halted h := by
  rw [show parserClock n k=s+(parserClock n k-s) by omega,steps_add,halted_frozen _ _ ⟨h,hh⟩]
  exact hh

/-- Complete native length check on every raw binary payload from the
prepared counted layout. The one fixed 22-state machine accepts iff
the input length is exactly n*k; malformed short or long tails both
reject, at one uniform polynomial clock measured in physical steps.
The counts are actual unary tape fields, not hidden numerical inputs. -/
theorem native_parser_total (L : List Symbol) (n k : Nat) (raw : List Bool)
    (hn:0<n) :
    (steps rowLoop (rowStart L n 0 k [] raw) (parserClock n k)).state=
      .halted (if raw.length=n*k then .accept else .reject) := by
  by_cases he:raw.length=n*k
  · obtain ⟨rows,hl,hw,hr⟩ := rows_of_length k n raw he
    have hne:rows≠[] := by intro h; rw [h] at hl; simp at hl; omega
    obtain ⟨s,hs,h⟩ := row_loop_polynomial L k rows hne hw
    rw [hl] at hs
    rw [hl,hr] at h
    rw [if_pos he]
    exact parser_clock_halt L n k raw s hs .accept (congrArg Config.state h)
  · rw [if_neg he]
    by_cases hk:raw.length<n*k
    · obtain ⟨s,hs,h⟩ := row_loop_short_polynomial L n k raw hn hk
      exact parser_clock_halt L n k raw s hs .reject h
    · have hlt:n*k<raw.length := by omega
      let front:=raw.take (n*k)
      let tail:=raw.drop (n*k)
      have hf : front.length=n*k := by simp [front,Nat.min_eq_left (Nat.le_of_lt hlt)]
      have ht : tail≠[] := by
        intro h
        have hlen := congrArg List.length h
        simp [tail,List.length_drop] at hlen
        omega
      have ha:front++tail=raw := List.take_append_drop _ _
      obtain ⟨rows,hl,hw,hr⟩ := rows_of_length k n front hf
      have hne:rows≠[] := by intro h; rw [h] at hl; simp at hl; omega
      obtain ⟨s,hs,h⟩ := row_loop_trailing_polynomial L k rows tail hne hw ht
      rw [hl] at hs
      rw [hl,hr,ha] at h
      exact parser_clock_halt L n k raw s hs .reject h

theorem rawWords_some_iff (k n : Nat) (raw : List Bool) :
    (rawWords k n raw).1.isSome=true ↔ raw.length=n*k := by
  induction n generalizing raw with
  | zero =>
    simp [rawWords]
  | succ n ih =>
    obtain ⟨ht,_⟩ := takePass_exact k raw
    by_cases hk:k≤raw.length
    · simp [rawWords,ht,hk,ih,Nat.add_mul,Nat.one_mul,List.length_drop]
      omega
    · simp [rawWords,ht,hk,Nat.add_mul,Nat.one_mul]
      omega

/-- Verified physical acceptance is exactly the strict C1088 rawWords
success predicate. That routine's word boundaries are interpreted from
the preserved raw binary payload and width; the native checker does
not yet materialize separate accumulator register lanes. -/
theorem native_parser_rawWords (L : List Symbol) (n k : Nat) (raw : List Bool)
    (hn:0<n) :
    ((steps rowLoop (rowStart L n 0 k [] raw) (parserClock n k)).state=.halted .accept)
      ↔ (rawWords k n raw).1.isSome=true := by
  rw [native_parser_total L n k raw hn,rawWords_some_iff]
  by_cases h:raw.length=n*k
  · simp [h]
  · simp [h]

#print axioms rows_of_length
#print axioms native_parser_total
#print axioms rawWords_some_iff
#print axioms native_parser_rawWords
end ATG.PaperIVPhysical1093
