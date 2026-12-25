import PaperIHardPrefixFamily

/-! Same hard hull terminal decision countermodel interface. The full
missing prefix is now proved, not assumed: it is the real omitted path
assignment consequence. The two remaining represented construction
clauses are the genuine through-zero and one-row extension histories. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.PaperII PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalAmbient
open PaperI.OrdinaryVerifier
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

def hardRepresentedPrefix (G : AdviceSeed) (q b n E F : AProgram) (j : (hull G).Num) : Prop :=
  ∃ W : (hull G).Str,(hull G).length W=(hardPrefixArgs G q b n E F j) 4∧
    Eval (hull G) (hardPrefixNums G q b n j)
      (sTuple (namedStr G E) W (namedStr G F)) (validNativeTraceFormula .search)

theorem hardPrefix_top_missing (G : AdviceSeed) (L : Nat→Layout)
    (hf : ∀ᶠ i in (U : Filter Nat),Fits (L i)) (om : PathOmission G L)
    (q b n t h N k base E F : AProgram) (raw : Nat→Bits)
    (hE : ∀ᶠ i in (U : Filter Nat),sr G E i=marked (L i)∧sr G F i=mark (raw i))
    (hm : ∀ᶠ i in (U : Filter Nat),nr G q i=(L i).q∧nr G b i=width (L i).q∧
      nr G n i=(raw i).length∧nr G h i=(L i).h∧nr G N i=(L i).N∧nr G k i=(L i).k∧
      nr G base i=pathBase (L i)∧(L i).h<(raw i).length∧(L i).h+2+(L i).k≤nr G t i) :
    ¬OrdinarySatI (hull G) (hardPrefixFamily G q b n E F (namedNum G t)) := by
  intro hs
  obtain ⟨W,_,hW⟩:=(hardPrefixFamily_correct G q b n E F (namedNum G t)).2.mp hs
  exact absent_full_hard_history G L hf om q b n t h N k base E F raw hE hm ⟨W,hW⟩

theorem hardPrefix_refutes_ordinary (G : AdviceSeed) (L : Nat→Layout)
    (hf : ∀ᶠ i in (U : Filter Nat),Fits (L i)) (om : PathOmission G L)
    (q b n t h N k base E F : AProgram) (raw : Nat→Bits)
    (hE : ∀ᶠ i in (U : Filter Nat),sr G E i=marked (L i)∧sr G F i=mark (raw i))
    (hm : ∀ᶠ i in (U : Filter Nat),nr G q i=(L i).q∧nr G b i=width (L i).q∧
      nr G n i=(raw i).length∧nr G h i=(L i).h∧nr G N i=(L i).N∧nr G k i=(L i).k∧
      nr G base i=pathBase (L i)∧(L i).h<(raw i).length∧(L i).h+2+(L i).k≤nr G t i)
    (hinit : hardRepresentedPrefix G q b n E F (hull G).zero)
    (hext : ∀ j,(hull G).le ((hull G).add j (hull G).one) (namedNum G t)→
       hardRepresentedPrefix G q b n E F j→hardRepresentedPrefix G q b n E F ((hull G).add j (hull G).one))
    (hsel : ∀ A : (hull G).Str,∃ z : (hull G).Num,PaperI.TerminalAmbient.Selected (hull G)
       (fun j=>Yes ambient ((emb G).str A) ((emb G).str (hardPrefixFamily G q b n E F j))) (namedNum G t) z)
    (ν : NEnv (hull G)) (s : SEnv (hull G)) :
    ¬Holds (hull G) ν s OrdinaryUDecFormula ∧ ¬Holds (hull G) ν s OrdinaryTDecFormula := by
  apply reserved_refute_ordinary G (hardPrefixFamily G q b n E F) (namedNum G t)
    (fun j _=>(hardPrefixFamily_correct G q b n E F j).1)
    ((hardPrefixFamily_correct G q b n E F _).2.mpr hinit)
    (hardPrefix_top_missing G L hf om q b n t h N k base E F raw hE hm) _ hsel ν s
  intro j hj hSat
  exact (hardPrefixFamily_correct G q b n E F _).2.mpr
    (hext j hj ((hardPrefixFamily_correct G q b n E F j).2.mp hSat))

/-- Both literal negative decision and every fixed expanded positive
lower-bound failure are witnessed in ONE and the same hard advice hull.
The absent full prefix follows from the single PathOmission assumption.
Only actual represented zero/one-row construction and selected boundary
for the actual raw family are retained as premises. -/
theorem actual_joint_hard_countermodel (G : AdviceSeed) (scale : Nat→Nat) (P : Nat→Nat→Nat→Nat)
    (L : Nat→Layout) (hL : ∀ i,L i=hardLayout (scale i) (P i))
    (ht : ∀ᶠ i in (U : Filter Nat),3≤scale i)
    (hP : ∀ᶠ i in (U : Filter Nat),∀ j<heightK (scale i),∀ v<widthN (scale i),P i j v<widthN (scale i))
    (om : PathOmission G L)
    (q b n t h N k base E F : AProgram) (raw : Nat→Bits)
    (hE : ∀ᶠ i in (U : Filter Nat),sr G E i=marked (L i)∧sr G F i=mark (raw i))
    (hm : ∀ᶠ i in (U : Filter Nat),nr G q i=(L i).q∧nr G b i=width (L i).q∧
      nr G n i=(raw i).length∧nr G h i=(L i).h∧nr G N i=(L i).N∧nr G k i=(L i).k∧
      nr G base i=pathBase (L i)∧(L i).h<(raw i).length∧(L i).h+2+(L i).k≤nr G t i)
    (hinit : hardRepresentedPrefix G q b n E F (hull G).zero)
    (hext : ∀ j,(hull G).le ((hull G).add j (hull G).one) (namedNum G t)→
       hardRepresentedPrefix G q b n E F j→hardRepresentedPrefix G q b n E F ((hull G).add j (hull G).one))
    (hsel : ∀ A : (hull G).Str,∃ z : (hull G).Num,PaperI.TerminalAmbient.Selected (hull G)
       (fun j=>Yes ambient ((emb G).str A) ((emb G).str (hardPrefixFamily G q b n E F j))) (namedNum G t) z) :
    (∀ ν s,¬Holds (hull G) ν s OrdinaryUDecFormula ∧ ¬Holds (hull G) ν s OrdinaryTDecFormula) ∧
    (∀ d≥2,∀ ν s,¬Holds (hull G) ν s (LowerExpanded d)) := by
  have hf : ∀ᶠ i in (U : Filter Nat),Fits (L i) := (ht.and hP).mono (fun i hi=>hL i ▸ hardLayout_fits (scale i) hi.1 (P i) hi.2)
  refine ⟨fun ν s=>hardPrefix_refutes_ordinary G L hf om q b n t h N k base E F raw hE hm hinit hext hsel ν s,?_⟩
  intro d hd ν s
  apply hull_refutes_expanded_lower G scale P L hL ht hP om d hd E h N k base
    (hE.mono fun _ hi=>hi.1) _ ν s
  exact hm.mono fun _ hi=>⟨hi.2.2.2.1,hi.2.2.2.2.1,hi.2.2.2.2.2.1,hi.2.2.2.2.2.2.1⟩

#print axioms actual_joint_hard_countermodel
#print axioms hardPrefix_top_missing
#print axioms hardPrefix_refutes_ordinary
end
end PaperI.HardNative
