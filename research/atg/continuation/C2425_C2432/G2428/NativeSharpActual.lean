import FullAdapter
import NativeBisectionCode2428
namespace G2428
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVFOL
open ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVGrammarIndependence
open ATG.SevenNativeTheory2423 ATG.NativeSharpCode2428
noncomputable section

theorem SharpSyntax.standard {B : Bridge H} {n} {p : BForm n} {a : G2420.Sharp H n}
 (s : SharpSyntax B p a) (x : G2420.Args n) :
 Holds standardStructure x (bEmbed p) ↔ a.std x := by
 induction s with
 | openF p => exact (standard_open p x).trans (openCheck_correct p x).symm
 | not h ih => simp only [bEmbed,Holds,G2420.Sharp.std,ih]
 | and h j ih ij => simp only [bEmbed,Holds,G2420.Sharp.std,ih,ij]
 | or h j ih ij => simp only [bEmbed,Holds,G2420.Sharp.std,ih,ij]
 | imp h j ih ij =>
   simp only [bEmbed,Holds,G2420.Sharp.std,ih,ij]
   tauto
 | someLen t h ih =>
   rw [some_sem]
   simp only [standard_value,len,evalTerm,evalCode,size_bits,G2420.Sharp.std]
   simp only [Bridge.t]
   exact exists_congr (fun y=>and_congr_right (fun _=>ih (G2420.push y x)))
 | allLen t h ih =>
   rw [all_sem]
   simp only [standard_value,len,evalTerm,evalCode,size_bits,G2420.Sharp.std]
   simp only [Bridge.t]
   constructor
   · intro h y hy; exact (ih (G2420.push y x)).mp (h y hy)
   · intro h y hy; exact (ih (G2420.push y x)).mpr (h y hy)

theorem Bridge.sharp_coord_exact (B : Bridge H) {n} {p : BForm n} (hp : SharpB p)
 (x : G2420.Env H n) :
 Holds B.M (B.x x) (bEmbed p) ↔
 H.U.mem (fun m=>Holds standardStructure (G2420.Env.at x m) (bEmbed p)) := by
 rw [B.chosenSharp_ok hp x,(B.chosenSharp hp).coord]
 exact H.U.congr (H.U.mono (fun m _=>((B.chosenSharp_syntax hp).standard _).symm) H.U.whole)

theorem sharpCode_surj {n} {p : BForm n} (h : SharpB p) :
 ∃ s : ATG.NativeSharpCode2428.Sharp n, sharpB s=p := by
 induction h with
 | openF p => exact ⟨.openF p,rfl⟩
 | not h ih => obtain ⟨s,rfl⟩:=ih;exact ⟨.not s,rfl⟩
 | and h j ih ij => obtain ⟨s,rfl⟩:=ih;obtain ⟨t,rfl⟩:=ij;exact ⟨.and s t,rfl⟩
 | or h j ih ij => obtain ⟨s,rfl⟩:=ih;obtain ⟨t,rfl⟩:=ij;exact ⟨.or s t,rfl⟩
 | imp h j ih ij => obtain ⟨s,rfl⟩:=ih;obtain ⟨t,rfl⟩:=ij;exact ⟨.imp s t,rfl⟩
 | someLen t h ih => obtain ⟨s,rfl⟩:=ih;exact ⟨.someLen t s,rfl⟩
 | allLen t h ih => obtain ⟨s,rfl⟩:=ih;exact ⟨.allLen t s,rfl⟩

/-- Actual formed bisection witness, replacing the abstract BisectClosed
interface on the full advice hull. No native SAT/compiler premise is needed
for sharp ordinary induction. -/
theorem full_native_sharp (U : Ultrafilter Nat) {n} (p : BForm (n+1)) (hp : SharpB p)
 (x : Env (fullHull U).model n) : Holds (fullHull U).model x (ordinaryIND p) := by
 let B:=fullBridge U
 let H:=fullG U
 change Holds B.M x (ordinaryIND p)
 obtain ⟨r,rfl⟩:=B.env_surj x
 obtain ⟨s,hs⟩:=sharpCode_surj hp
 intro h0 hstep y
 obtain ⟨t,rfl⟩:=B.surj y
 by_contra hn
 have hbase := (holds_instance B.M _ z (B.x r)).mp h0
 rw [zero_value,show B.M.func .zero Fin.elim0=B.q H.zero from B.zero_quot,←B.x_push] at hbase
 have hyes := (B.sharp_coord_exact hp _).mp hbase
 have hbad : H.U.mem (fun m=>¬Holds standardStructure (G2420.Env.at (G2420.push t r) m) (bEmbed p)) :=
   H.U.neg_of_not (fun h=>hn (by rw [←B.x_push];exact (B.sharp_coord_exact hp _).mpr h))
 let c : Code (n+1) := .compose (sharpTest s)
 let w : H.Value := ⟨fun m=>evalCode (ATG.NativeBisectionCode2428.witness c)
   (G2420.push (t.val m) (G2420.Env.at r m)),
    by
      have hf := formed_rep U (ATG.NativeBisectionCode2428.witness c)
        (fun j=>(G2420.push t r j).val) (fun j=>(G2420.push t r j).property)
      change represented U (fun m=>evalCode (ATG.NativeBisectionCode2428.witness c)
        (G2420.Env.at (G2420.push t r) m)) at hf
      simpa only [G2420.push_at] using hf⟩
 have cross : H.U.mem (fun m=>Holds standardStructure (G2420.push (w.val m) (G2420.Env.at r m)) (bEmbed p) ∧
      ¬Holds standardStructure (G2420.push (w.val m+1) (G2420.Env.at r m)) (bEmbed p)) := by
   apply H.U.mono _ (H.U.inter hyes hbad)
   intro m hm
   simp only [G2420.push_at] at hm
   change Holds standardStructure (G2420.push (0 : Nat) (G2420.Env.at r m)) (bEmbed p) ∧
      ¬Holds standardStructure (G2420.push (t.val m) (G2420.Env.at r m)) (bEmbed p) at hm
   have hA : evalCode c (G2420.push (0 : Nat) (G2420.Env.at r m))≠0 := by
     change evalTerm (sharpTest s) _≠0
     rw [sharpTest_exact,hs]
     exact fun h=>(boolNum_false _).mp h hm.1
   have hN : evalCode c (G2420.push (t.val m) (G2420.Env.at r m))=0 := by
     change evalTerm (sharpTest s) _=0
     rw [sharpTest_exact,hs]
     exact (boolNum_false _).mpr hm.2
   have h := ATG.NativeBisectionCode2428.witness_spec c (t.val m) (G2420.Env.at r m) hA hN
   change _ ∧ evalTerm (sharpTest s) (G2420.push (w.val m) (G2420.Env.at r m))≠0 ∧
     evalTerm (sharpTest s) (G2420.push (w.val m+1) (G2420.Env.at r m))=0 at h
   rw [sharpTest_exact,sharpTest_exact,hs] at h
   exact ⟨Classical.byContradiction (fun he=>h.2.1 ((boolNum_false _).mpr he)),(boolNum_false _).mp h.2.2⟩
 have hw := (B.sharp_coord_exact hp (G2420.push w r)).mpr (H.U.mono
   (fun m e=>by simpa only [G2420.push_at] using e.1) cross)
 rw [B.x_push] at hw
 have hnxt := (holds_subst B.M _ _ _).mp (hstep (B.q w) hw)
 rw [successor_env,B.succ_quot,←B.x_push] at hnxt
 have hit := (B.sharp_coord_exact hp _).mp hnxt
 exact H.U.not_both (H.U.mono (fun m h=>by simpa only [G2420.push_at] using h) hit)
    (H.U.mono (fun _ h=>h.2) cross)

theorem fullS2Models_actual (U : Ultrafilter Nat) {D : G2420.Hull.Solver (fullG U)}
 {o : G2420.ArithOps (fullG U)} (C : Compiler (fullBridge U) D o) :
 Models (fullHull U).model S2PlusExtra := by
 let B:=fullBridge U
 refine ⟨(fullHull U).base_axioms ?_,?_⟩
 · intro n p x
   change Holds B.M x (pind p)
   rw [←bpind_open p]
   exact B.native_sigma_pind C _ (.sharp (.openF p)) x
 · rintro f (h|h)
   · rcases h with h|h
     · exact B.true_open f h
     · obtain ⟨n,p,hp,rfl⟩:=h
       exact closeAll_true _ _ (full_native_sharp U p hp)
   · exact B.native_sigma_extra C f h

#print axioms fullS2Models_actual
#print axioms Bridge.sharp_coord_exact
#print axioms full_native_sharp
end
end G2428
