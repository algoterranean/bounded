import KeyArithmetic
import NativeSharpActual
namespace ATG.KeyedNative2615
open ATG.AdviceNative2431 ATG.BinaryPVFormation ATG.BinaryPVFOL
open ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction ATG.BinaryPVInheritedInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVGrammarIndependence
open ATG.SevenNativeTheory2423 ATG.NativeSharpCode2428 G2428
noncomputable section
set_option maxHeartbeats 2000000
theorem keyed_native_sharp (key : Seq) (U : Ultrafilter Nat) (hk : PolySize key) {n} (p : BForm (n+1)) (hp : SharpB p)
 (x : Env (keyedHull key U).model n) : Holds (keyedHull key U).model x (ordinaryIND p) := by
 let B:=keyedBridge key U hk
 let H:=keyedG key U hk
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
      have hf := rep_formed key U (ATG.NativeBisectionCode2428.witness c)
        (fun j=>(G2420.push t r j).val) (fun j=>(G2420.push t r j).property)
      change Rep key U (fun m=>evalCode (ATG.NativeBisectionCode2428.witness c)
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

theorem keyedS2Models (key : Seq) (U : Ultrafilter Nat) (hk : PolySize key) {D : G2420.Hull.Solver (keyedG key U hk)}
 {o : G2420.ArithOps (keyedG key U hk)} (C : Compiler (keyedBridge key U hk) D o) :
 Models (keyedHull key U).model S2PlusExtra := by
 let B:=keyedBridge key U hk
 refine ⟨(keyedHull key U).base_axioms ?_,?_⟩
 · intro n p x
   change Holds B.M x (pind p)
   rw [←bpind_open p]
   exact B.native_sigma_pind C _ (.sharp (.openF p)) x
 · rintro f (h|h)
   · rcases h with h|h
     · exact B.true_open f h
     · obtain ⟨n,p,hp,rfl⟩:=h
       exact closeAll_true _ _ (keyed_native_sharp key U hk p hp)
   · exact B.native_sigma_extra C f h


#print axioms keyed_native_sharp
#print axioms keyedS2Models
end
end ATG.KeyedNative2615
