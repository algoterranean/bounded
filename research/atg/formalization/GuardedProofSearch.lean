import GuardedProofRowCode
import GuardedPrimeOnlyPresentation

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def finiteAxiomStage (c : Nat.Partrec.Code) (k : Nat) : List Nat :=
  (List.range k).filterMap (baseAxiomEmit c)

theorem finiteAxiomStage_prim (c : Nat.Partrec.Code) : Primrec (finiteAxiomStage c) :=
  Primrec.listFilterMap Primrec.list_range ((baseAxiomEmit_prim c).comp Primrec.snd)

theorem finiteAxiomStage_exact (c : Nat.Partrec.Code) (k j : Nat) :
    j∈finiteAxiomStage c k ↔ ∃ i<k,baseAxiomEmit c i=some j := by
  simp [finiteAxiomStage,List.mem_filterMap]

theorem finiteAxiomStage_mono (c : Nat.Partrec.Code) (k l : Nat) (h:k≤l)
    (p : FullFormula) : proofAxioms (finiteAxiomStage c k) p →
    proofAxioms (finiteAxiomStage c l) p := by
  simp only [proofAxioms,finiteAxiomStage_exact]
  rintro ⟨j,hj,he⟩
  exact ⟨j,hj.trans_le h,he⟩

theorem finiteAxiomStage_union (c : Nat.Partrec.Code) (T : Theory)
    (hc : ∀ z,T z↔∃ n,godelFull z∈c.eval n) :
    T = fun p=>∃ k,proofAxioms (finiteAxiomStage c k) p := by
  funext p
  apply propext
  rw [hc,←baseAxiomEmit_exact]
  simp only [proofAxioms,finiteAxiomStage_exact]
  exact ⟨fun ⟨j,hj⟩=>⟨j+1,j,Nat.lt_succ_self _,hj⟩,fun ⟨k,j,hj,he⟩=>⟨j,he⟩⟩

def stagedProofCheck (c : Nat.Partrec.Code) (k : Nat) (rs : List (List Nat)) (goal : Nat) : Bool :=
  codedProofCheck (finiteAxiomStage c k) rs goal

theorem stagedProofCheck_exact (c : Nat.Partrec.Code) (T : Theory)
    (hc : ∀ z,T z↔∃ n,godelFull z∈c.eval n) (p : FullFormula) :
    Provable T p ↔ ∃ k rs,stagedProofCheck c k rs (godelFull p)=true := by
  rw [finiteAxiomStage_union c T hc,directed_union_provable _ (finiteAxiomStage_mono c)]
  exact exists_congr (fun k=>codedProofCheck_exact (finiteAxiomStage c k) p)

abbrev RawProofSearchInput := Nat × List (List Nat) × Nat

/-- Explicit emitter from a natural record: decode a finite stage, reverse
chronological coded proof rows and goal. Emit the actual goal only if check
passes and the supplied closure checker accepts. -/
def stagedEmit (c : Nat.Partrec.Code) (closed : Nat→Bool) (n : Nat) : Option Nat :=
  let x:=Denumerable.ofNat RawProofSearchInput n
  if stagedProofCheck c x.1 x.2.1 x.2.2 && closed x.2.2 then some x.2.2 else none

theorem stagedEmit_exact (c : Nat.Partrec.Code) (T : Theory)
    (hc : ∀ z,T z↔∃ n,godelFull z∈c.eval n)
    (closed : Nat→Bool) (hClosed : ∀ p,closed (godelFull p)=true ↔ fullScoped 0 0 p)
    (p : FullFormula) :
    (∃ n,stagedEmit c closed n=some (godelFull p)) ↔ syntacticClosed T p := by
  rw [syntacticClosed,stagedProofCheck_exact c T hc p]
  constructor
  · rintro ⟨n,hn⟩
    let x := Denumerable.ofNat RawProofSearchInput n
    change (if stagedProofCheck c x.1 x.2.1 x.2.2 && closed x.2.2 then some x.2.2 else none)=some (godelFull p) at hn
    split at hn
    · rename_i hh
      have he : x.2.2=godelFull p := Option.some.inj hn
      rw [he,Bool.and_eq_true] at hh
      exact ⟨(hClosed p).mp hh.2,⟨x.1,x.2.1,hh.1⟩⟩
    · simp at hn
  · rintro ⟨hs,k,rs,hp⟩
    refine ⟨Encodable.encode (α:=RawProofSearchInput) (k,rs,godelFull p),?_⟩
    simp [stagedEmit,hp,(hClosed p).mpr hs]

/-- Exactly isolates the remaining recursion obligation: the finite numeric
rule checker and closed scope test. The axiom-stage enumeration and witness
dovetail are actual Mathlib partial recursion, not additional assumptions. -/
theorem syntactic_enum_of_checker
    (hCheck : Primrec (fun x : List Nat × List (List Nat) × Nat =>
      codedProofCheck x.1 x.2.1 x.2.2))
    (closed : Nat→Bool) (hClosedR : Primrec closed)
    (hClosed : ∀ p,closed (godelFull p)=true ↔ fullScoped 0 0 p) :
    ∀ T : Theory,GodelEnumerable T→GodelEnumerable (syntacticClosed T) := by
  intro T hT
  obtain ⟨c,hc⟩:=hT
  have hS : Primrec (fun x : RawProofSearchInput=>stagedProofCheck c x.1 x.2.1 x.2.2) :=
    hCheck.comp (((finiteAxiomStage_prim c).comp Primrec.fst).pair Primrec.snd)
  have hP : Primrec (fun x : RawProofSearchInput=>
      if stagedProofCheck c x.1 x.2.1 x.2.2 && closed x.2.2 then some x.2.2 else none) := by
    have hG : Primrec (fun x : RawProofSearchInput=>x.2.2) := Primrec.snd.comp Primrec.snd
    have hb := (Primrec.eq.comp hS (Primrec.const true)).and
      (Primrec.eq.comp (hClosedR.comp hG) (Primrec.const true))
    have hh : PrimrecPred (fun x : RawProofSearchInput=>(stagedProofCheck c x.1 x.2.1 x.2.2 && closed x.2.2)=true) := hb.of_eq (fun x=>by simp only [Bool.and_eq_true])
    exact Primrec.ite hh (Primrec.option_some.comp hG) (Primrec.const none)
  have hE : Primrec (stagedEmit c closed) :=
    hP.comp (Primrec.ofNat RawProofSearchInput)
  have hPart : Partrec (fun n=>(stagedEmit c closed n : Part Nat)) := Computable.ofOption hE.to_comp
  obtain ⟨d,hd⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hPart)
  refine ⟨d,fun p=>?_⟩
  rw [←stagedEmit_exact c T hc closed hClosed p]
  constructor
  · rintro ⟨n,hn⟩
    exact ⟨n,by simp [hd,hn]⟩
  · rintro ⟨n,hn⟩
    exact ⟨n,by simpa [hd] using hn⟩

#print axioms finiteAxiomStage_prim
#print axioms finiteAxiomStage_union
#print axioms stagedProofCheck_exact
#print axioms stagedEmit_exact
#print axioms syntactic_enum_of_checker
end
end ATG.GuardedResourcePrograms
