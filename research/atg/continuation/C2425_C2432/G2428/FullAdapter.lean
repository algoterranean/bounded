import NativeSigma
import FullNumericAdvice
namespace G2428
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVCut
open Filter
noncomputable section

def largeOf (U : Ultrafilter Nat) : G2420.Large where
 mem := fun p=>∀ᶠ m in (U : Filter Nat),p m
 whole := Filter.Eventually.of_forall (fun _=>True.intro)
 proper := fun h=>Filter.eventually_const.mp h
 mono := fun h hp=>hp.mono h
 inter := fun hp hq=>hp.and hq
 split := fun p=>by
   classical
   by_cases h : ∀ᶠ m in (U : Filter Nat),p m
   · exact Or.inl h
   · exact Or.inr (Ultrafilter.eventually_not.mpr h)

theorem lengthRep (U : Ultrafilter Nat) {x : Nat→Nat} (hx : represented U x) :
 represented U (fun m=>G2420.bits (x m)) := by
 have h := formed_rep U Code.len (fun (_ : Fin 1)=>x) (fun _=>hx)
 simpa only [evalCode,size_bits] using h

theorem prefixRep (U : Ultrafilter Nat) {x i : Nat→Nat} (hx : represented U x)
 (_hi : represented U i) : represented U (fun m=>G2420.pref (x m) (i m)) := by
 let k : Nat→Nat := fun m=>G2420.bits (x m)-i m
 have hk : represented U k := small_index U hx
   (Filter.Eventually.of_forall (fun m=>by rw [size_bits]; exact Nat.sub_le _ _))
 have h := formed_rep U Code.msp ![x,k] (by
   intro j
   cases j using Fin.cases
   · exact hx
   · rename_i l
     rw [Fin.eq_zero l]
     exact hk)
 simpa only [evalCode,msp,G2420.pref,k,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one] using h

def fullG (U : Ultrafilter Nat) : G2420.Hull where
 U := largeOf U
 rep := represented U
 const := fun k=>core_represented U (.advice _ (PolyMag.constant k))
 equiv := fun hx h=>represented_equiv U hx (h.mono (fun _ e=>e.symm))
 half := fun {x} hx=>by
   have h1 : represented U (fun _=>1) := core_represented U (.advice _ (PolyMag.constant 1))
   have h := formed_rep U Code.msp ![x,(fun _=>1)] (by
     intro j
     cases j using Fin.cases
     · exact hx
     · rename_i l
       rw [Fin.eq_zero l]
       exact h1)
   simpa only [evalCode,msp,pow_one,Fin.isValue,Matrix.cons_val_zero,Matrix.cons_val_one] using h
 length := lengthRep U
 succ := fun hx=>formed_rep U Code.succ (fun _=>_) (fun _=>hx)
 prefixRep := prefixRep U
 small := fun hx hi=>small_index U hx (hi.mono (fun m e=>by rwa [size_bits]))

def fullBridge (U : Ultrafilter Nat) : Bridge (fullG U) where
 M := (fullHull U).model
 q := fun a=>(fullHull U).qmk a.val a.property
 surj := fun a=>⟨(fullHull U).pick a,(fullHull U).pick_mk a⟩
 eqv := fun a b=>(fullHull U).mk_eq a.val b.val a.property b.property
 lev := fun a b=>(fullHull U).le_coord a.val b.val a.property b.property
 formed := fun t x=>(fullHull U).term_rep t (fun j=>(x j).val) (fun j=>(x j).property)
 term := fun t x=>(fullHull U).value_coord t (fun j=>(x j).val) (fun j=>(x j).property)

/-- Exact source proof-theory model, now on the actual full numerical advice
quotient. Remaining premises are represented raw terminal/witness evidence,
paid arithmetic programs, and the two explicit checker compilation interfaces. -/
theorem fullS2Models (U : Ultrafilter Nat) {D : G2420.Hull.Solver (fullG U)}
 {o : G2420.ArithOps (fullG U)} (C : Compiler (fullBridge U) D o)
 (bc : BisectClosed (fullBridge U)) :
 ATG.SevenNativeTheory2423.Models (fullHull U).model ATG.SevenNativeTheory2423.S2PlusExtra := by
 refine ⟨(fullHull U).base_axioms ?_,(fullBridge U).native_s2_extra C bc⟩
 intro n p x
 change ATG.BinaryPVFOL.Holds (fullBridge U).M x (ATG.BinaryPVProof.pind p)
 rw [←ATG.SevenNativeTheory2423.bpind_open p]
 exact (fullBridge U).native_sigma_pind C _ (.sharp (.openF p)) x

#print axioms fullS2Models
#print axioms prefixRep
#print axioms fullG
#print axioms fullBridge
end
end G2428
