import PackCheck
namespace G2436
open ATG.BinaryPVFormation ATG.BinaryPVBoundedInduction ATG.BinaryPVFOL
open ATG.NativeSharpCode2428 ATG.AdviceNative2431 G2428
noncomputable section

/-- Only an actual fixed formed Cook checker remains as an input. The
object-level normal form, polynomial majorant, finite pack checker,
paid arithmetic, sharp ordinary IND and PIND are already proved.
The source predicate accepts one actual numeric witness within the
actual formed bound, not an arbitrary semantic language. -/
def FixedCook (H : G2420.Hull) (D : G2420.Hull.Solver H) : Prop :=
 ∀ {n : Nat} (W : Term (n+1)) (q : Term (n+2)),
  (∀ x w,evalTerm q (push w x)=1→w<evalTerm W x) →
  ∀ x : G2420.Env H n,∃ A : G2420.Hull.Strict H D,
    ∀ m v w,A.test m v w ↔
      evalTerm q (push w (push v (G2420.Env.at x m)))=1

/-- Discharge all native Compiler fields from the single fixed formed Cook
interface. Majorants are built syntactically and both checker kinds are
formed explicitly. -/
noncomputable def actualCompiler {H : G2420.Hull} (B : Bridge H)
 {D : G2420.Hull.Solver H} (o : G2420.ArithOps H)
 (cook : FixedCook H D) : Compiler B D o where
 someMajor := fun {_n} t {_p} a h=>by
   obtain ⟨M,hm,_,_⟩ := native_majorants o t h
   exact ⟨M,hm⟩
 allMajor := fun {_n} t {_p} a h=>by
   obtain ⟨M,_,hM,hpos⟩ := native_majorants o t h
   obtain ⟨W,q,hW,hq⟩ := partial_pack_formed o t M h
   have hb : ∀ x w,evalTerm q (push w x)=1→w<evalTerm W x := by
     intro x w hw
     have he : x = push (x 0) (fun j=>x j.succ) := by
       funext j;cases j using Fin.cases <;>rfl
     rw [he,hq] at hw
     rw [he,hW]
     exact ((boolNum_true _).mp hw).1
   refine ⟨M,hM,hpos,fun x=>?_⟩
   obtain ⟨A,hA⟩ := cook W q hb x
   refine ⟨A,fun m v w=>?_⟩
   rw [hA,hq,boolNum_true]
   rfl
 finalQuery := fun {_n} {_p} a h x=>by
   obtain ⟨W,q,hW,hq⟩ := bounded_normal_check o h
   have hb : ∀ x w,evalTerm q (push w x)=1→w<evalTerm W x := by
     intro x w hw
     rw [hq,boolNum_true] at hw
     exact hw.1
   obtain ⟨A,hA⟩ := cook W q hb x
   refine ⟨A,fun m v w=>?_⟩
   rw [hA,hq,boolNum_true,hW]
   rfl

theorem fullS2Cook (U : Ultrafilter Nat) {D : G2420.Hull.Solver (fullG U)}
 (cook : FixedCook (fullG U) D) :
 ATG.SevenNativeTheory2423.Models (fullHull U).model ATG.SevenNativeTheory2423.S2PlusExtra :=
 fullS2Final U (actualCompiler (fullBridge U) (fullArith U) cook)

#print axioms actualCompiler
#print axioms fullS2Cook
end
end G2436
