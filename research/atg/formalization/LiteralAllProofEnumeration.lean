import LiteralContextComplete
import GuardedActualProofEnumeration

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def allTheorems (T : Theory) : Theory := fun p=>Provable T p
def allSemanticConsequences (T : Theory) : Theory :=
  fun p=>∀ M : Model.{0,0},Satisfies M T→∀ n s,Holds M n s p

theorem allTheorems_semantic (T : Theory) : allTheorems T=allSemanticConsequences T := by
  funext p
  exact propext (literal_complete T p)

theorem stagedEmit_all_exact (c : Nat.Partrec.Code) (T : Theory)
    (hc : ∀ z,T z↔∃ n,godelFull z∈c.eval n) (p : FullFormula) :
    (∃ n,stagedEmit c (fun _=>true) n=some (godelFull p))↔allTheorems T p := by
  rw [allTheorems,stagedProofCheck_exact c T hc p]
  constructor
  · rintro ⟨n,hn⟩
    let x := Denumerable.ofNat RawProofSearchInput n
    change (if stagedProofCheck c x.1 x.2.1 x.2.2 && true then some x.2.2 else none)=some (godelFull p) at hn
    split at hn
    · rename_i hh
      have he : x.2.2=godelFull p := Option.some.inj hn
      rw [he,Bool.and_true] at hh
      exact ⟨x.1,x.2.1,hh⟩
    · simp at hn
  · rintro ⟨k,rs,hp⟩
    refine ⟨Encodable.encode (α:=RawProofSearchInput) (k,rs,godelFull p),?_⟩
    simp [stagedEmit,hp]

/-- Genuine primitive-recursive emitter of all literal conclusions,
    without filtering for closed formulas. -/
theorem stagedEmit_all_prim (c : Nat.Partrec.Code) : Primrec (stagedEmit c (fun _=>true)) := by
  have hCheck : Primrec (fun x : List Nat × List (List Nat) × Nat =>
      codedProofCheck x.1 x.2.1 x.2.2) := numericProofCheck_prim.of_eq numericProofCheck_exact
  have hS : Primrec (fun x : RawProofSearchInput=>stagedProofCheck c x.1 x.2.1 x.2.2) :=
    hCheck.comp (((finiteAxiomStage_prim c).comp Primrec.fst).pair Primrec.snd)
  have hG : Primrec (fun x : RawProofSearchInput=>x.2.2) := Primrec.snd.comp Primrec.snd
  have hP : Primrec (fun x : RawProofSearchInput=>
      if stagedProofCheck c x.1 x.2.1 x.2.2 && true then some x.2.2 else none) := by
    apply Primrec.ite _ (Primrec.option_some.comp hG) (Primrec.const none)
    exact (Primrec.eq.comp hS (Primrec.const true)).of_eq (fun x=>by simp)
  exact hP.comp (Primrec.ofNat RawProofSearchInput)

theorem actual_all_syntactic_enum (T : Theory) (hT : GodelEnumerable T) :
    GodelEnumerable (allTheorems T) := by
  obtain ⟨c,hc⟩:=hT
  have hPart : Partrec (fun n=>(stagedEmit c (fun _=>true) n : Part Nat)) :=
    Computable.ofOption (stagedEmit_all_prim c).to_comp
  obtain ⟨d,hd⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hPart)
  refine ⟨d,fun p=>?_⟩
  rw [←stagedEmit_all_exact c T hc p]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by simp [hd,hn]⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by simpa [hd] using hn⟩

theorem actual_all_semantic_enum (T : Theory) (hT : GodelEnumerable T) :
    GodelEnumerable (allSemanticConsequences T) :=
  allTheorems_semantic T ▸ actual_all_syntactic_enum T hT

theorem actual_semantic_enum (T : Theory) (hT : GodelEnumerable T) :
    GodelEnumerable (semanticClosed T) :=
  (literal_semanticClosed_eq_syntacticClosed_all T).symm ▸ actual_syntactic_enum T hT

end
end ATG.GuardedResourcePrograms
#print axioms ATG.GuardedResourcePrograms.stagedEmit_all_exact
#print axioms ATG.GuardedResourcePrograms.stagedEmit_all_prim
#print axioms ATG.GuardedResourcePrograms.actual_all_syntactic_enum
#print axioms ATG.GuardedResourcePrograms.actual_all_semantic_enum
#print axioms ATG.GuardedResourcePrograms.actual_semantic_enum
