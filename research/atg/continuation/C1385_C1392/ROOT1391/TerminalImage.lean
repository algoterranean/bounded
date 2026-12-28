import Std
namespace ROOT1391

theorem terminal_after_prefix {W R : Type}
    (Prefix : Prop) (Q : R → Prop)
    (winning : ∀ z, ¬Prefix ∨ ¬Q z)
    (yes : Prop) (Val : W → Prop)
    (recordNO : ¬yes → ∃ z, Q z)
    (recordYES : yes → ∀ w, Val w → ∃ z, Q z)
    (hp : Prefix) : yes ∧ ∀ w, ¬Val w := by
  classical
  have hn : ∀ z, ¬Q z := fun z hq => (winning z).elim (fun h => h hp) (fun h => h hq)
  have hy : yes := by
    by_cases h : yes
    · exact h
    · obtain ⟨z,hz⟩ := recordNO h
      exact False.elim (hn z hz)
  exact ⟨hy, fun w hw => by
    obtain ⟨z,hz⟩ := recordYES hy w hw
    exact hn z hz⟩

theorem successful_final_panels {Hist W : Type}
    (Prefix : Hist → Prop) (Val : Hist → W → Prop)
    (Full : Hist → W → Prop)
    (noFull : ∀ h w, ¬Full h w)
    (assembly : ∀ h w, Prefix h → Val h w → Full h w)
    (h : Hist) (hp : Prefix h) : ∀ w, ¬Val h w :=
  fun w hw => noFull h w (assembly h w hp hw)

theorem terminal_language_sound {F Hist W : Type}
    (pref : Hist → Prop) (next : Hist → F) (Val : F → W → Prop)
    (sound : ∀ h, pref h → ∀ w, ¬Val (next h) w)
    (f : F) (hit : ∃ h, pref h ∧ next h = f) :
    ∀ w, ¬Val f w := by
  obtain ⟨h,hp,he⟩ := hit
  rw [← he]
  exact sound h hp

theorem no_self_inference :
    ∃ (Safe Valid Bad : Prop), ¬Safe ∧ Valid ∧ Bad ∧ (Safe → ¬Valid) := by
  exact ⟨False,True,True,id,trivial,trivial,fun h => False.elim h⟩

#print axioms terminal_after_prefix
#print axioms successful_final_panels
#print axioms terminal_language_sound
#print axioms no_self_inference
end ROOT1391
