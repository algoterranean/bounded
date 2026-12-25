import PaperISparseCutTrace1073

/-! The two actual fixed-clock packed histories agree in the shared cut,
conditional only on an actual fixed polynomial reference native code.
The independent compiler of that reference is not asserted here. -/
namespace PaperI.SparsePair1073
open PaperI.Native PaperI.SparseEnumeration1072 PaperI.SparseCounterCode1072
open PaperI.SparseHorizon1073 PaperI.SparseCutTrace1073
open PaperI.RankFormula PaperI.TransitionProof
open ATG.PaperII.PCMCutoff (iter)
open ATG.PaperII.Loader
open ATG.PaperII.FairProducer (iterate iterate_chain)
open ATG.TwoSorted ATG.CanonicalStrings ATG.NonstandardStrings ATG.NonstandardArithmetic
open ATG.PowerGrammarHorizon ATG.GrammarCut Filter
noncomputable section
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def finalState (C:Code)(F:Bits)(T:Nat):Nat:=
  (iterate (step .search (some C) F) (initial .search (some C) T) T).state

/-- Exactly the unimplemented fixed native reference premise. -/
def Reference (s:Nat)(R:Code)(a:Nat):Prop:=
  Legal .search R∧1≤a∧∀ F:Bits,
    finalState R F ((F.length+2)^a)=if D s F then R.q else R.q+1

theorem approximant_state (s J:Nat)(F:Bits)(hs:1≤s)(hJ:F.length≤2^(J+2)):
    finalState (nativeCode s J) F (clock s F.length)=if D s F then q J else q J+1:=by
  let T:=clock s F.length
  let C:=nativeCode s J
  have h:=clock_large s F.length hs
  have hterm:=PaperI.SparseTerminal1073.clocked_native s J F T hJ h.1 h.2
  dsimp only at hterm
  rw [iter_eq] at hterm
  have hinv:=checked_trace_inv (SparseCounterCode1072.marked_valid s J)
    (history_rows C F T) T le_rfl
  have hb:=hinv.1
  change ((makeChain (step .search (some C) F) (initial .search (some C) T) T).getD T (initial .search (some C) T)).state ≤ C.q+1 at hb
  rw [←iterate_chain] at hb
  change finalState C F T≤q J+1 at hb
  change q J≤finalState C F T∧(finalState C F T=q J↔D s F=true) at hterm
  change finalState C F T=_
  cases hd:D s F <;>simp [hd] at hterm ⊢ <;>omega

theorem eventual_agreement (s:Nat)(R:Code)(a:Nat)(href:Reference s R a)(hs:1≤s)
    (F:Nat→Bits)(hF:Poly (ofSeq fun i=>(F i).length)):
    ∀ᶠ i in (U:Filter Nat),∀ v:Bool,
      (finalState (nativeCode s (depth i)) (F i) (clock s (F i).length)=if v then q (depth i) else q (depth i)+1)↔
      (finalState R (F i) (((F i).length+2)^a)=if v then R.q else R.q+1):=by
  exact (cofinal_horizon F hF).mono fun i hi=>by
    rw [approximant_state s (depth i) (F i) hs hi,href.2.2 (F i)]
    intro v
    cases hd:D s (F i) <;> cases v <;>simp [hd]

theorem reference_retained (s:Nat)(R:Code)(a:Nat)(href:Reference s R a)
    (F:Nat→Bits)(hF:Poly (ofSeq fun i=>(F i).length)):
    Poly (Len (ofStrings fun i=>history R (F i) (((F i).length+2)^a))):=by
  apply history_retained (fun _=>R) (fun _=>markedCode .search R) F _
    (fun _=>serialize_exact _ _ href.1) (std_poly R.q) hF
  exact poly_pow_seq _ (poly_add_seq _ _ hF (std_poly 2)) a

theorem standard_pair_failure (s:Nat)(R:Code)(a:Nat)(href:Reference s R a)
    (E:Bits)(c:Nat)(hc:0<c):
    ∃ F,¬term E F (c*(F.length+2)^s)∨
      yes E F (c*(F.length+2)^s)≠decide (finalState R F ((F.length+2)^a)=R.q):=by
  obtain ⟨F,hF⟩:=diagonal_failure s E c hc
  refine ⟨F,?_⟩
  have h:=href.2.2 F
  rcases hF with hn|hy
  · exact Or.inl hn
  · right
    rw [h]
    cases hd:D s F <;>simp [hd] at hy ⊢ <;>exact hy

#print axioms approximant_state
#print axioms eventual_agreement
#print axioms reference_retained
#print axioms standard_pair_failure
end
end PaperI.SparsePair1073
