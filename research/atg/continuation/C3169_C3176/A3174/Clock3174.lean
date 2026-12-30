import Reclock3166
namespace A3174
open PaperI

theorem first_failure {Q : Type} (fits : Q→Prop) (qs : List Q)
    (h:∃ q∈qs,¬fits q) :
    ∃ prior q rest,qs=prior++q::rest ∧
      (∀ x∈prior,fits x) ∧ ¬fits q := by
  classical
  induction qs with
  | nil=>simp at h
  | cons q qs ih =>
    by_cases hq:fits q
    · have hd:∃ z∈qs,¬fits z := by
        obtain ⟨z,hz,hn⟩:=h
        rcases List.mem_cons.mp hz with he|hm
        · subst z;exact False.elim (hn hq)
        · exact ⟨z,hm,hn⟩
      obtain ⟨p,z,s,he,hp,hz⟩:=ih hd
      refine ⟨q::p,z,s,by simp [he],?_,hz⟩
      intro x hx
      rcases List.mem_cons.mp hx with heq|hm
      · simpa [heq] using hq
      · exact hp x hm
    · exact ⟨[],q,qs,rfl,by simp,hq⟩

/-- Earliest bad clock in a real canonical source replay has a large
computed frontier, under the actual fixed solver's structural runtime
upper bound. Every earlier elapsed has an actual packed old clock. -/
theorem first_wide_clock {Q : Type} (qs : List Q)
    (b t w : Q→Nat) (C K d : Nat) (hC:C≤d)
    (hb:∀ q,1≤b q) (ht:∀ q,1≤t q)
    (cost:∀ q,t q≤(b q)^C*2^(K*w q))
    (bad:∃ q∈qs,(b q)^d<t q) :
    ∃ prior q rest,qs=prior++q::rest ∧
       (∀ x∈prior,∃ oldClock,Native.checkPackedClock (b x) (t x) d oldClock=true) ∧
       (b q)^(d-C)<2^(K*w q) := by
  have hbad:∃ q∈qs,¬t q≤(b q)^d := by
    obtain ⟨q,hq,htq⟩:=bad
    exact ⟨q,hq,by omega⟩
  obtain ⟨p,q,s,he,hp,hq⟩:=first_failure (fun x=>t x≤(b x)^d) qs hbad
  refine ⟨p,q,s,he,?_,A3166.failed_clock_width _ _ _ _ _ hC (cost q) (by omega)⟩
  intro x hx
  exact Native.packedClock_exists (hb x) (ht x) (hp x hx)

#print axioms first_failure
#print axioms first_wide_clock
end A3174
