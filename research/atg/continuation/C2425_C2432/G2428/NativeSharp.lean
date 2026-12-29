import NativeQuotient
namespace G2428
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.SevenNativeTheory2423 ATG.BinaryPVProof ATG.BinaryPVGrammarIndependence
noncomputable section

/-- Ordinary Boolean evaluation of actual formed open PV expressions. -/
def openCheck {n : Nat} : OpenFormula n → G2420.Args n → Bool
 | .falsum,_=>false
 | .eq a b,x=>decide (evalTerm a x=evalTerm b x)
 | .le a b,x=>decide (evalTerm a x≤evalTerm b x)
 | .not p,x=>!openCheck p x
 | .and p q,x=>openCheck p x && openCheck q x
 | .or p q,x=>openCheck p x || openCheck q x
 | .imp p q,x=>!openCheck p x || openCheck q x

theorem openCheck_correct {n : Nat} (p : OpenFormula n) (x : G2420.Args n) :
 openCheck p x=true ↔ standardEval x p := by
 induction p <;> simp_all [openCheck,standardEval,Bool.or_eq_true]
 case imp p q hp hq =>
   by_cases h : openCheck p x = true
   · simp [h, hp.mp h]
   · have e : openCheck p x = false := Bool.eq_false_of_not_eq_true h
     simp only [e,true_or,true_iff]
     intro k
     exact False.elim (h (hp.mpr k))
 case not p hp =>
   exact ⟨fun e h=>Bool.noConfusion (e.symm.trans (hp.mpr h)),fun h=>Bool.eq_false_of_not_eq_true (fun e=>h (hp.mp e))⟩

inductive SharpSyntax (B : Bridge H) : {n : Nat} → BForm n → G2420.Sharp H n → Prop where
 | openF {n} (p : OpenFormula n) : SharpSyntax B (.openF p) (.atom (openCheck p))
 | not {n} {p : BForm n} {a} : SharpSyntax B p a → SharpSyntax B (.not p) (.neg a)
 | and {n} {p q : BForm n} {a b} : SharpSyntax B p a → SharpSyntax B q b → SharpSyntax B (.and p q) (.and a b)
 | or {n} {p q : BForm n} {a b} : SharpSyntax B p a → SharpSyntax B q b → SharpSyntax B (.or p q) (.or a b)
 | imp {n} {p q : BForm n} {a b} : SharpSyntax B p a → SharpSyntax B q b → SharpSyntax B (.imp p q) (.or (.neg a) b)
 | someLen {n} (t : Term n) {p : BForm (n+1)} {a} : SharpSyntax B p a → SharpSyntax B (.someLE (len t) p) (.someLen (B.t t) a)
 | allLen {n} (t : Term n) {p : BForm (n+1)} {a} : SharpSyntax B p a → SharpSyntax B (.allLE (len t) p) (.allLen (B.t t) a)

def SharpWitness (B : Bridge H) (p : BForm n) (q : G2420.Sharp H n) : Prop :=
 ∀ x : G2420.Env H n, Holds B.M (B.x x) (bEmbed p) ↔ q.holds x

theorem Bridge.sharp_translate (B : Bridge H) {n : Nat} {p : BForm n} (hp : SharpB p) :
 ∃ q : G2420.Sharp H n, SharpSyntax B p q ∧ SharpWitness B p q := by
 induction hp with
 | openF p =>
   refine ⟨.atom (openCheck p),.openF p,?_⟩
   intro x
   rw [bEmbed,B.open_coord]
   change _ ↔ H.U.mem (fun m=>openCheck p (G2420.Env.at x m)=true)
   exact H.U.congr (H.U.mono (fun m _=>(openCheck_correct p _).symm) H.U.whole)
 | not h ih =>
   obtain ⟨p,sp,hp⟩:=ih
   exact ⟨.neg p,.not sp,fun x=>by simp only [bEmbed,Holds,G2420.Sharp.holds,hp x]⟩
 | and h j ih ij =>
   obtain ⟨p,sp,hp⟩:=ih
   obtain ⟨q,sq,hq⟩:=ij
   exact ⟨.and p q,.and sp sq,fun x=>by simp only [bEmbed,Holds,G2420.Sharp.holds,hp x,hq x]⟩
 | or h j ih ij =>
   obtain ⟨p,sp,hp⟩:=ih
   obtain ⟨q,sq,hq⟩:=ij
   exact ⟨.or p q,.or sp sq,fun x=>by simp only [bEmbed,Holds,G2420.Sharp.holds,hp x,hq x]⟩
 | imp h j ih ij =>
   obtain ⟨p,sp,hp⟩:=ih
   obtain ⟨q,sq,hq⟩:=ij
   refine ⟨.or (.neg p) q,.imp sp sq,fun x=>?_⟩
   simp only [bEmbed,Holds,G2420.Sharp.holds,hp x,hq x]
   exact ⟨fun h=>by by_cases e:p.holds x; exact Or.inr (h e); exact Or.inl e,
     fun h e=>h.resolve_left (fun hn=>hn e)⟩
 | someLen t h ih =>
   obtain ⟨p,sp,hp⟩:=ih
   refine ⟨.someLen (B.t t) p,.someLen t sp,fun x=>?_⟩
   rw [some_sem]
   change _ ↔ ∃ y : H.Value, H.U.mem (fun m=>y.val m≤G2420.bits (evalTerm t (G2420.Env.at x m))) ∧ p.holds (G2420.push y x)
   constructor
   · rintro ⟨y,hy,h⟩
     obtain ⟨a,rfl⟩:=B.surj y
     exact ⟨a,(B.sharp_bound t x a).mp hy,(hp _).mp (by rwa [B.x_push])⟩
   · rintro ⟨a,ha,h⟩
     exact ⟨B.q a,(B.sharp_bound t x a).mpr ha,by simpa only [B.x_push] using (hp _).mpr h⟩
 | allLen t h ih =>
   obtain ⟨p,sp,hp⟩:=ih
   refine ⟨.allLen (B.t t) p,.allLen t sp,fun x=>?_⟩
   rw [all_sem]
   change _ ↔ ∀ y : H.Value, H.U.mem (fun m=>y.val m≤G2420.bits (evalTerm t (G2420.Env.at x m))) → p.holds (G2420.push y x)
   constructor
   · intro h a ha
     apply (hp _).mp
     rw [B.x_push]
     exact h (B.q a) ((B.sharp_bound t x a).mpr ha)
   · intro h y hy
     obtain ⟨a,rfl⟩:=B.surj y
     rw [←B.x_push]
     exact (hp _).mpr (h a ((B.sharp_bound t x a).mp hy))

def Bridge.chosenSharp (B : Bridge H) {n} {p : BForm n} (hp : SharpB p) :
 G2420.Sharp H n := Classical.choose (B.sharp_translate hp)

theorem Bridge.chosenSharp_ok (B : Bridge H) {n} {p : BForm n} (hp : SharpB p) :
 SharpWitness B p (B.chosenSharp hp) := (Classical.choose_spec (B.sharp_translate hp)).2

theorem Bridge.chosenSharp_syntax (B : Bridge H) {n} {p : BForm n} (hp : SharpB p) :
 SharpSyntax B p (B.chosenSharp hp) := (Classical.choose_spec (B.sharp_translate hp)).1

/-- Only the explicit standard binary bisection program's representability
remains an interface here, not the induction property itself. -/
def BisectClosed (B : Bridge H) : Prop :=
 ∀ {n} {p : BForm (n+1)} (hp : SharpB p) (x : G2420.Env H n) (t : H.Value),
 H.rep (fun m=>G2420.bisect (fun y=>(B.chosenSharp hp).check (G2420.push y (G2420.Env.at x m)))
   (G2420.bits (t.val m)) 0 (t.val m))

theorem Bridge.native_sharp_ind (B : Bridge H) (bc : BisectClosed B)
 {n} (p : BForm (n+1)) (hp : SharpB p) (x : Env B.M n) :
 Holds B.M x (ordinaryIND p) := by
 let q := B.chosenSharp hp
 have hq : SharpWitness B p q := B.chosenSharp_ok hp
 obtain ⟨z,rfl⟩:=B.env_surj x
 intro h0 hs y
 have hb := (holds_instance B.M _ ATG.BinaryPVBaseAxioms.z (B.x z)).mp h0
 rw [zero_value,show B.M.func .zero Fin.elim0 = B.q H.zero from B.zero_quot,←B.x_push] at hb
 have base := (hq _).mp hb
 have step : ∀ a : H.Value,q.holds (G2420.push a z) →
   q.holds (G2420.push ⟨fun m=>a.val m+1,H.succ a.property⟩ z) := by
   intro a ha
   have h := (hq _).mpr ha
   rw [B.x_push] at h
   have hnext := (holds_subst B.M _ _ _).mp (hs (B.q a) h)
   rw [successor_env,B.succ_quot,←B.x_push] at hnext
   exact (hq _).mp hnext
 obtain ⟨a,rfl⟩:=B.surj y
 rw [←B.x_push]
 exact (hq _).mpr (G2420.sharp_ordinary_IND q z (bc hp z) base step a)

theorem Bridge.native_sharp_extra (B : Bridge H) (bc : BisectClosed B) : ExtraModel B.M SharpIND := by
 rintro f ⟨n,p,hp,rfl⟩
 exact closeAll_true B.M _ (B.native_sharp_ind bc p hp)

#print axioms openCheck_correct
#print axioms Bridge.sharp_translate
#print axioms Bridge.native_sharp_ind
#print axioms Bridge.native_sharp_extra
end
end G2428
