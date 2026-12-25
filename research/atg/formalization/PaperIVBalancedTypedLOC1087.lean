import PaperIVBalancedTypedSelectors1087

namespace ATG.PaperIVBalanced1087
open ATG.TwoSorted FullFormula ATG.StandardV0 ATGPaperIIIV0Arith
open PaperIVBalanced1078 PaperIVBalanced1079 PaperIVBalanced1080 PaperIVBalanced1081 PaperIVBalanced1083 PaperIVBalanced1085
open SparsePLSPoint

def CurrentLink (n:Nat) (A B:stdCanonical.Str) : Prop :=
  ∀ i:Nat,i≤n→(stdCanonical.bit i A↔stdCanonical.bit i B)
def CandidateLink {n k l w:Nat} (L:LOC n k l w) (A C:stdCanonical.Str) : Prop :=
  ∀ i:Nat,i≤n→∀ v:Nat,v≤sourceR n k→tableM stdCanonical (sourceR n k) i v (nextSelector L)→
    (stdCanonical.bit v A↔stdCanonical.bit i C)

theorem current_link_exact (n:Nat) (A B:stdCanonical.Str)
    (ha:stdCanonical.bit stdCanonical.zero A) (hb:stdCanonical.bit stdCanonical.zero B) :
    CurrentLink n A B ↔ readInput n A=readInput n B := by
  constructor
  · intro h
    funext j
    exact bool_of_true_iff _ _ ((h (j.val+1) (by omega)))
  · intro h i hi
    by_cases h0:i=0
    · subst i;exact ⟨fun _=>hb,fun _=>ha⟩
    · let j:Fin n:=⟨i-1,by omega⟩
      have he:j.val+1=i:=by dsimp [j];omega
      have hh:=congrFun h j
      change readNat A (j.val+1)=readNat B (j.val+1) at hh
      rw [he] at hh
      change (readNat A i=true↔readNat B i=true)
      rw [hh]

theorem candidate_link_exact {n k l w:Nat} (L:LOC n k l w) (A C:stdCanonical.Str)
    (hA:GateWitness stdCanonical (sourceR n k) (sourceM n k) (sourceDescriptor L.N) A)
    (hC:stdCanonical.bit stdCanonical.zero C) :
    CandidateLink L A C ↔ readInput n C=L.next (readInput n A) := by
  constructor
  · intro h
    funext j
    let v:=codeWire (outputWire (L.nout j))
    have hv:v≤sourceR n k:=Nat.le_of_lt (codeWire_bound _)
    have hi:j.val+1≤n:=by omega
    have hs:tableM stdCanonical (sourceR n k) (j.val+1) v (nextSelector L) :=
      (next_selector_bit L _ _ hi hv).mpr (nextCode_index L j).symm
    have hbit:=bool_of_true_iff (readNat A v) (readNat C (j.val+1)) (h _ hi v hv hs)
    change readNat C (j.val+1)=valuation L.N true (readInput n A) (outputWire (L.nout j))
    rw [←source_witness_eval L.N A hA]
    exact hbit.symm
  · intro h i hi v hv hs
    have he: v=nextCode L i:=(next_selector_bit L i v hi hv).mp hs
    by_cases h0:i=0
    · subst i;have hv0:v=0:=he
      subst v
      exact ⟨fun _=>hC,fun _=>hA.1.2.2⟩
    · let j:Fin n:=⟨i-1,by omega⟩
      have hj:j.val+1=i:=by dsimp [j];omega
      rw [←hj,nextCode_index L j] at he
      have hh:=congrFun h j
      change readNat C (j.val+1)=valuation L.N true (readInput n A) (outputWire (L.nout j)) at hh
      rw [hj,←source_witness_eval L.N A hA,←he] at hh
      change (readNat A v=true↔readNat C i=true)
      rw [hh]

def TypedCertificate {n k l w:Nat} (L:LOC n k l w) (x:Fin n→Bool) : Prop :=
    ∃ A B C,GateWitness stdCanonical (sourceR n k) (sourceM n k) (sourceDescriptor L.N) A ∧
      GateWitness stdCanonical (sourceR n l) (sourceM n l) (sourceDescriptor L.C) B ∧
      GateWitness stdCanonical (sourceR n l) (sourceM n l) (sourceDescriptor L.C) C ∧
      CurrentLink n A B ∧ CandidateLink L A C ∧
      ¬OriginalCostLess stdCanonical (sourceR n l) w (costSelector L) C B ∧ readInput n A=x

theorem typed_certificate_optimal {n k l w:Nat} (L:LOC n k l w) (x:Fin n→Bool) :
    TypedCertificate L x ↔ L.optimal x := by
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hcur,hnext,hcost,hx⟩
    have hcur' := (current_link_exact n A B hA.1.2.2 hB.1.2.2).mp hcur
    have hnext' := (candidate_link_exact L A C hA hC.1.2.2).mp hnext
    have hl := fun h=>hcost ((original_cost_lexical L C B hC hB).mpr h)
    rw [←hcur',hx,hnext',hx] at hl
    exact (loc_lexical_optimal L x).mp hl
  · intro hopt
    let A:=sourceVector L.N x
    let B:=sourceVector L.C x
    let C:=sourceVector L.C (L.next x)
    have hA:=sourceVector_witness L.N x
    have hB:=sourceVector_witness L.C x
    have hC:=sourceVector_witness L.C (L.next x)
    have hIA:readInput n A=x:=sourceVector_input L.N x
    have hIB:readInput n B=x:=sourceVector_input L.C x
    have hIC:readInput n C=L.next x:=sourceVector_input L.C (L.next x)
    refine ⟨A,B,C,hA,hB,hC,(current_link_exact n A B hA.1.2.2 hB.1.2.2).mpr (hIA.trans hIB.symm),
      (candidate_link_exact L A C hA hC.1.2.2).mpr (by rw [hIA,hIC]),?_,hIA⟩
    intro hcost
    have hl:LexLess PaperI.NativeFormula.listModel (L.cost (readInput n C)) (L.cost (readInput n B)) w :=
      (original_cost_lexical L C B hC hB).mp hcost
    rw [hIC,hIB] at hl
    exact (loc_lexical_optimal L x).mpr hopt hl

theorem original_typed_totality_iff {n k l w:Nat} (L:LOC n k l w) :
    OriginalLocalOpt stdCanonical (sourceR n k) (sourceR n l) (sourceM n k) (sourceM n l) n w
      (sourceDescriptor L.N) (sourceDescriptor L.C) (nextSelector L) (costSelector L) ↔ ∃ x,L.optimal x := by
  constructor
  · rintro ⟨A,B,C,hA,hB,hC,hcur,hnext,hcost⟩
    exact ⟨readInput n A,(typed_certificate_optimal L _).mp ⟨A,B,C,hA,hB,hC,hcur,hnext,hcost,rfl⟩⟩
  · rintro ⟨x,hx⟩
    obtain ⟨A,B,C,hA,hB,hC,hcur,hnext,hcost,_⟩:=(typed_certificate_optimal L x).mpr hx
    exact ⟨A,B,C,hA,hB,hC,hcur,hnext,hcost⟩

theorem typed_original_totality {n k l w:Nat} (L:LOC n k l w) :
    OriginalLocalOpt stdCanonical (sourceR n k) (sourceR n l) (sourceM n k) (sourceM n l) n w
      (sourceDescriptor L.N) (sourceDescriptor L.C) (nextSelector L) (costSelector L) := by
  obtain ⟨x,hx⟩:=finite_fixed_exists L.next (fun u=>unsignedValue (L.cost u))
  exact (original_typed_totality_iff L).mpr ⟨x,(normalized_fixed_iff L.next (fun u=>unsignedValue (L.cost u)) x).mp hx⟩

end ATG.PaperIVBalanced1087
