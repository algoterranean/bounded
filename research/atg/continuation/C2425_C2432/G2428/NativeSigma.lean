import NativeSharp
namespace G2428
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.SevenNativeTheory2423
noncomputable section

/-- Syntax translation relation. Every node has its actual child syntax.
The bounded quantifier majorants are explicit formed/arithmetic terms. -/
inductive Translated (B : Bridge H) : {n : Nat} → BForm n → G2420.Sigma H n → Prop where
 | sharp {n} {p : BForm n} (hp : SharpB p) :
     Translated B p (.sharp (B.chosenSharp hp))
 | and {n} {p q : BForm n} {a b} :
     Translated B p a → Translated B q b → Translated B (.and p q) (.and a b)
 | or {n} {p q : BForm n} {a b} :
     Translated B p a → Translated B q b → Translated B (.or p q) (.or a b)
 | someLE {n} (t : Term n) (M : Term n) {p : BForm (n+1)} {a} :
     Translated B p a → Translated B (.someLE t p) (.someLE (B.t t) (B.t M) a)
 | allLen {n} (t : Term n) (M : Term n) {p : BForm (n+1)} {a} :
     Translated B p a → Translated B (.allLE (len t) p) (.allLen (B.t t) (B.t M) a)

/-- Translation transports literal archived satisfaction; it does not
assume that normal form is equivalent to the formula. -/
theorem Translated.holds {B : Bridge H} {n} {p : BForm n} {a : G2420.Sigma H n}
 (h : Translated B p a) (x : G2420.Env H n) :
 Holds B.M (B.x x) (bEmbed p) ↔ a.holds x := by
 induction h with
 | sharp hp => exact B.chosenSharp_ok hp x
 | and h j ih ij => simp only [bEmbed,Holds,G2420.Sigma.holds,ih,ij]
 | or h j ih ij => simp only [bEmbed,Holds,G2420.Sigma.holds,ih,ij]
 | someLE t M h ih =>
   rw [some_sem]
   change _ ↔ ∃ y : H.Value, H.U.mem (fun m=>y.val m≤evalTerm t (G2420.Env.at x m)) ∧ _
   constructor
   · rintro ⟨y,hy,hh⟩
     obtain ⟨a,rfl⟩:=B.surj y
     exact ⟨a,(B.bound t x a).mp hy, (ih (G2420.push a x)).mp (by rwa [B.x_push])⟩
   · rintro ⟨a,ha,hh⟩
     exact ⟨B.q a,(B.bound t x a).mpr ha,by simpa only [B.x_push] using (ih (G2420.push a x)).mpr hh⟩
 | allLen t M h ih =>
   rw [all_sem]
   change _ ↔ ∀ y : H.Value, H.U.mem (fun m=>y.val m≤G2420.bits (evalTerm t (G2420.Env.at x m))) → _
   constructor
   · intro hh a ha
     apply (ih (G2420.push a x)).mp
     rw [B.x_push]
     exact hh (B.q a) ((B.sharp_bound t x a).mpr ha)
   · intro hh y hy
     obtain ⟨a,rfl⟩:=B.surj y
     rw [←B.x_push]
     exact (ih (G2420.push a x)).mpr (hh a ((B.sharp_bound t x a).mp hy))

/-- Structural compiler step: one supplies only a formed polynomial-length
majorant and raw Cook maps for the specific partial-pack matrix. -/
structure Compiler (B : Bridge H) (D : G2420.Hull.Solver H) (o : G2420.ArithOps H) where
 someMajor : ∀ {n} (t : Term n) {p : BForm (n+1)} (a : G2420.Sigma H (n+1)), Translated B p a →
   ∃ M : Term n, ∀ x y, y≤(B.t t).run x → (a.normal o).bound.run (G2420.push y x)≤(B.t M).run x
 allMajor : ∀ {n} (t : Term n) {p : BForm (n+1)} (a : G2420.Sigma H (n+1)), Translated B p a →
   ∃ M : Term n,
     (∀ x y, y≤G2420.bits ((B.t t).run x) → (a.normal o).bound.run (G2420.push y x)≤(B.t M).run x) ∧
     (∀ x,(B.t M).run x>0) ∧
     ∀ x : G2420.Env H n, ∃ C : G2420.Hull.Strict H D, ∀ m v z,C.test m v z ↔
       G2420.PackCheck ((B.t M).run (G2420.Env.at x m))
        (min (G2420.bits v) (G2420.bits ((G2420.Term.inclusive o (B.t t)).run (G2420.Env.at x m)))) z
        (fun i w=>w<(a.normal o).bound.run (G2420.push i (G2420.Env.at x m)) ∧
          (a.normal o).check (G2420.push i (G2420.Env.at x m)) w=true)
 finalQuery : ∀ {n} {p : BForm (n+1)} (a : G2420.Sigma H (n+1)), Translated B p a → ∀ (x : G2420.Env H n),
   ∃ A : G2420.Hull.Strict H D, ∀ m v w,A.test m v w ↔
    w<(a.normal o).bound.run (G2420.push v (G2420.Env.at x m)) ∧
    (a.normal o).check (G2420.push v (G2420.Env.at x m)) w=true

theorem Bridge.compile_sigma (B : Bridge H) {D : G2420.Hull.Solver H}
 {o : G2420.ArithOps H} (C : Compiler B D o) {n} {p : BForm n} (hp : SigmaOne p) :
 ∃ a : G2420.Sigma H n, Translated B p a ∧ a.compiled o D := by
 induction hp with
 | sharp hp =>
   exact ⟨.sharp (B.chosenSharp hp),.sharp hp,True.intro⟩
 | and h j ih ij =>
   obtain ⟨a,ha,hc⟩:=ih
   obtain ⟨b,hb,hd⟩:=ij
   exact ⟨.and a b,.and ha hb,⟨hc,hd⟩⟩
 | or h j ih ij =>
   obtain ⟨a,ha,hc⟩:=ih
   obtain ⟨b,hb,hd⟩:=ij
   exact ⟨.or a b,.or ha hb,⟨hc,hd⟩⟩
 | someLE t h ih =>
   obtain ⟨a,ha,hc⟩:=ih
   obtain ⟨M,hM⟩:=C.someMajor t a ha
   exact ⟨.someLE (B.t t) (B.t M) a,.someLE t M ha,⟨hc,hM⟩⟩
 | allLen t h ih =>
   obtain ⟨a,ha,hc⟩:=ih
   obtain ⟨M,hM⟩:=C.allMajor t a ha
   exact ⟨.allLen (B.t t) (B.t M) a,.allLen t M ha,⟨hc,hM⟩⟩

theorem Bridge.native_sigma_pind (B : Bridge H) {D : G2420.Hull.Solver H}
 {o : G2420.ArithOps H} (C : Compiler B D o) {n} (p : BForm (n+1)) (hp : SigmaOne p)
 (x : Env B.M n) : Holds B.M x (bpind p) := by
 obtain ⟨a,ha,hc⟩:=B.compile_sigma C hp
 obtain ⟨z,rfl⟩:=B.env_surj x
 obtain ⟨A,hA⟩:=C.finalQuery a ha z
 apply (bpind_sem B.M p _).mpr
 intro h0 hs y
 rw [B.zero_quot,←B.x_push] at h0
 have base := (ha.holds _).mp h0
 have step : ∀ v : H.Value,a.holds (G2420.push (H.halfV v) z) → a.holds (G2420.push v z) := by
   intro v hv
   have h := (ha.holds _).mpr hv
   rw [B.x_push,←B.half_quot] at h
   have hn:=hs (B.q v) h
   rw [←B.x_push] at hn
   exact (ha.holds _).mp hn
 obtain ⟨v,rfl⟩:=B.surj y
 rw [←B.x_push]
 exact (ha.holds _).mpr (G2420.Sigma.full_PIND o a hc z A hA base step v)

theorem Bridge.native_sigma_extra (B : Bridge H) {D : G2420.Hull.Solver H}
 {o : G2420.ArithOps H} (C : Compiler B D o) : ExtraModel B.M SigmaPIND := by
 rintro f ⟨n,p,hp,rfl⟩
 exact closeAll_true B.M _ (B.native_sigma_pind C p hp)

theorem Bridge.native_s2_extra (B : Bridge H) {D : G2420.Hull.Solver H}
 {o : G2420.ArithOps H} (C : Compiler B D o) (bc : BisectClosed B) :
 ExtraModel B.M S2PlusExtra := by
 rintro f (h|h)
 · rcases h with h|h
   · exact B.true_open f h
   · exact B.native_sharp_extra bc f h
 · exact B.native_sigma_extra C f h

#print axioms Translated.holds
#print axioms Bridge.compile_sigma
#print axioms Bridge.native_sigma_pind
#print axioms Bridge.native_sigma_extra
#print axioms Bridge.native_s2_extra
end
end G2428
