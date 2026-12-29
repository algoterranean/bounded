import Std
namespace R2361

-- Integer scaling of empirical error ≤τ/8 and threshold 3τ/4.
theorem heavy_pass (trueMass est tau : Int)
    (ht : 0 ≤ tau) (h : tau ≤ trueMass) (err : 8*(trueMass-est) ≤ tau) :
    6*tau ≤ 8*est := by omega

theorem certificate_sound (trueMass est tau : Int)
    (h : 6*tau ≤ 8*est) (err : 8*(est-trueMass) ≤ tau) :
    5*tau ≤ 8*trueMass := by omega

theorem density_trim (mass bad bound : Nat)
    (hm : 2*bound ≤ mass) (hb : bad ≤ bound) :
    bound ≤ mass-bad := by omega

theorem two_trim (mass bad1 bad2 bound : Nat)
    (hm : 4*bound ≤ mass) (h1 : bad1 ≤ bound) (h2 : bad2 ≤ bound) :
    2*bound ≤ mass-bad1-bad2 := by omega

theorem split_mass (a b t : Nat) (h : 2*t ≤ a+b) : t ≤ a ∨ t ≤ b := by omega

theorem common_mask_pass {A : Type} (S G1 G2 : A → Prop)
    (next : A → Prop) (a : A)
    (h : S a ∧ G1 a ∧ G2 a ∧ next a) :
    S a ∧ G1 a ∧ G2 a := ⟨h.1,h.2.1,h.2.2.1⟩

theorem heavy_count_transfer {N C : Type}
    (heavy : N → Prop) (hit : N → Prop)
    (cert : N → C) (ok : N → C → Prop)
    (synthesis : ∀ n, heavy n → ok n (cert n))
    (verify : ∀ n c, ok n c → hit n) :
    ∀ n, heavy n → hit n := fun n h => verify n (cert n) (synthesis n h)

-- Any qualifying actual selected circuit leads to a genuine per-parameter
-- verifier-hit predicate, whereas one literal sample only proves one hit.
theorem decoded_hit {A C W : Type}
    (Cert : C → Prop) (eval : C → A → W)
    (Good : A → W → Prop)
    (covers : ∀ c, Cert c → ∃ a,Good a (eval c a))
    (c : C) (hc : Cert c) :
    ∃ a, ∃ w,Good a w := by
  obtain ⟨a,ha⟩ := covers c hc
  exact ⟨a,eval c a,ha⟩

#print axioms heavy_pass
#print axioms certificate_sound
#print axioms density_trim
#print axioms two_trim
#print axioms split_mass
#print axioms common_mask_pass
#print axioms heavy_count_transfer
#print axioms decoded_hit
end R2361
