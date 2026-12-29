import Sigma
import SevenNativeTheory2423

namespace G2428
open ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.SevenNativeTheory2423 ATG.BinaryPVGrammarIndependence
noncomputable section

/-- Interface of the actual quotient of the represented coordinate numbers.
The closure field only asks for actual formed terms. The equality and order
fields describe the quotient; no induction or satisfaction transfer is assumed. -/
structure Bridge (H : G2420.Hull) where
 M : Structure
 q : H.Value → M.Carrier
 surj : Function.Surjective q
 eqv : ∀ a b, q a = q b ↔ H.equivV a b
 lev : ∀ a b, M.le (q a) (q b) ↔ H.U.mem (fun m=>a.val m≤b.val m)
 formed : ∀ {n} (t : Term n) (x : G2420.Env H n),
   H.rep (fun m=>evalTerm t (G2420.Env.at x m))
 term : ∀ {n} (t : Term n) (x : G2420.Env H n),
   value M t (fun j=>q (x j)) = q ⟨fun m=>evalTerm t (G2420.Env.at x m),formed t x⟩

def Bridge.t (B : Bridge H) (a : Term n) : G2420.Term H n :=
 ⟨evalTerm a,B.formed a⟩
def Bridge.x (B : Bridge H) (x : G2420.Env H n) : Env B.M n := fun j=>B.q (x j)

theorem Bridge.x_push (B : Bridge H) (x : G2420.Env H n) (y : H.Value) :
 B.x (G2420.push y x) = extend (B.q y) (B.x x) := by
 funext j
 cases j using Fin.cases <;> rfl

theorem Bridge.env_surj (B : Bridge H) (x : Env B.M n) :
 ∃ y : G2420.Env H n, B.x y=x := by
 choose y hy using fun j=>B.surj (x j)
 exact ⟨y,funext hy⟩

theorem size_bits (a : Nat) : a.size=G2420.bits a := by
 induction a using Nat.strong_induction_on with
 | h a ih =>
   by_cases e:a=0
   · simp [e,G2420.bits]
   · have hp : a>0 := by omega
     have hq : a/2<a := by omega
     have hh := ATG.BinaryPVBaseAxioms.size_half a e
     change a.size = (a/2^1).size+1 at hh
     simp only [pow_one] at hh
     rw [ih _ hq,G2420.bits_half a hp] at hh
     have hb : G2420.bits a>0 := by simp [G2420.bits,e]
     omega

theorem Bridge.zero_quot (B : Bridge H) :
 zeroM B.M=B.q H.zero := by
 let x : G2420.Env H 0 := Fin.elim0
 have h := B.term (z : Term 0) x
 rw [zero_value] at h
 exact h

theorem Bridge.succ_quot (B : Bridge H) (a : H.Value) :
 B.M.func .succ (fun _=>B.q a)=B.q ⟨fun m=>a.val m+1,H.succ a.property⟩ := by
 let x : G2420.Env H 1 := fun _=>a
 exact B.term (succ (.var 0) : Term 1) x

theorem Bridge.half_quot (B : Bridge H) (a : H.Value) :
 halfM B.M (B.q a)=B.q (H.halfV a) := by
 let x : G2420.Env H 1 := fun _=>a
 have h:=B.term (ms (.var 0) one : Term 1) x
 have hf : (fun j=>value B.M (![.var 0,one] j) (B.x x)) = ![B.q a,oneM B.M] := by
   funext j
   cases j using Fin.cases
   · rfl
   · rename_i k
     rw [Fin.eq_zero k]
     exact one_value B.M (B.x x)
 change B.M.func .msp (fun j=>value B.M (![.var 0,one] j) (B.x x)) = _ at h
 rw [hf] at h
 exact h

theorem Bridge.bound (B : Bridge H) (t : Term n) (x : G2420.Env H n) (a : H.Value) :
 B.M.le (B.q a) (value B.M t (B.x x)) ↔ H.U.mem (fun m=>a.val m≤evalTerm t (G2420.Env.at x m)) := by
 unfold Bridge.x
 rw [B.term t x,B.lev]

theorem Bridge.sharp_bound (B : Bridge H) (t : Term n) (x : G2420.Env H n) (a : H.Value) :
 B.M.le (B.q a) (value B.M (len t) (B.x x)) ↔ H.U.mem (fun m=>a.val m≤G2420.bits (evalTerm t (G2420.Env.at x m))) := by
 rw [B.bound]
 simp only [len,evalTerm,evalCode,size_bits]

theorem Bridge.open_coord (B : Bridge H) {n} (p : OpenFormula n) (x : G2420.Env H n) :
 Holds B.M (B.x x) (embedOpen p) ↔ H.U.mem (fun m=>standardEval (G2420.Env.at x m) p) := by
 induction p with
 | falsum => exact ⟨False.elim,fun h=>H.U.proper h⟩
 | eq a b =>
   change (value B.M a (B.x x)=value B.M b (B.x x)) ↔ _
   unfold Bridge.x
   rw [B.term a x,B.term b x,B.eqv]
   rfl
 | le a b =>
   change B.M.le (value B.M a (B.x x)) (value B.M b (B.x x)) ↔ _
   unfold Bridge.x
   rw [B.term a x,B.term b x,B.lev]
   rfl
 | not p ih =>
   simp only [embedOpen,Holds,standardEval,ih]
   exact ⟨H.U.neg_of_not,fun h hn=>H.U.not_both hn h⟩
 | and p q hp hq =>
   simp only [embedOpen,Holds,standardEval,hp,hq]
   exact ⟨fun h=>H.U.inter h.1 h.2,fun h=>⟨H.U.mono (fun _ e=>e.1) h,H.U.mono (fun _ e=>e.2) h⟩⟩
 | or p q hp hq =>
   simp only [embedOpen,Holds,standardEval,hp,hq]
   constructor
   · rintro (h|h)
     · exact H.U.mono (fun _ e=>Or.inl e) h
     · exact H.U.mono (fun _ e=>Or.inr e) h
   · intro h
     rcases H.U.split (fun m=>standardEval (G2420.Env.at x m) p) with hp|hp
     · exact Or.inl hp
     · exact Or.inr (H.U.mono (fun _ e=>e.1.resolve_left e.2) (H.U.inter h hp))
 | imp p q hp hq =>
   simp only [embedOpen,Holds,standardEval,hp,hq]
   constructor
   · intro h
     rcases H.U.split (fun m=>standardEval (G2420.Env.at x m) p) with hyes|hno
     · exact H.U.mono (fun _ a _=>a) (h hyes)
     · exact H.U.mono (fun _ a e=>(a e).elim) hno
   · intro h hyes
     exact H.U.mono (fun _ e=>e.1 e.2) (H.U.inter h hyes)

theorem Bridge.true_open (B : Bridge H) : ExtraModel B.M TrueOpen := by
 rintro f ⟨n,p,h,rfl⟩
 apply closeAll_true
 intro x
 obtain ⟨y,rfl⟩ := B.env_surj x
 apply (B.open_coord p y).mpr
 apply H.U.mono _ H.U.whole
 intro m _
 exact (standard_open p _).mp (h _)

#print axioms size_bits
#print axioms Bridge.zero_quot
#print axioms Bridge.succ_quot
#print axioms Bridge.half_quot
#print axioms Bridge.open_coord
#print axioms Bridge.true_open
end
end G2428
