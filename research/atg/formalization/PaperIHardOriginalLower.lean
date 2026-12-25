import PaperIHardDistinguishedLower
import PaperIInvalidSearchTrace

namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.VirtualWordSyntax PaperI.InvalidSearchTrace PaperI.TransitionProof
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 3000000
set_option linter.constructorNameAsVariable false

theorem lowerVirtual_eval (M : Model) (p : Formula) (hp : noStringEquality p) (ν : NEnv M) (E Z Y F O a : M.Str)
    (hf : projectionSpec M ν (lowerPhysical M E Z Y) 2 F)
    (ho : projectionSpec M ν (lowerPhysical M E Z Y) 3 O)
    (ha : projectionSpec M ν (lowerPhysical M E Z Y) 5 a) :
    Eval M ν (lowerPhysical M E Z Y) (virtFormula lowerView 0 p) ↔
      Eval M ν (lowerStrs M E Z F O Y a) p := by
  let s:=lowerPhysical M E Z Y
  let v:=lowerStrs M E Z F O Y a
  apply virtual_eval_noeq M lowerView s v (depthAgrees M ν)
    (depthAgrees_push M ν) _ _ _ hp 0 ν (fun j=>by simp)
  · intro k μ j h
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · by_cases h4:j=4
        · subst j;rfl
        · have hs : projectionSpec M ν s j (v j) := by
            by_cases h2:j=2
            · subst j;exact hf
            · by_cases h3:j=3
              · subst j;exact ho
              · simpa [v,lowerStrs,h0,h1,h2,h3,h4] using projectionSpec_tail M ν s j a h2 h3 ha
          simp only [lowerView,h0,h1,h4,if_false,evalTerm]
          rw [projectionLen_depth M ν μ s k j h,hs.1]
  · intro k μ j i h
    by_cases h0:j=0
    · subst j;rfl
    · by_cases h1:j=1
      · subst j;rfl
      · by_cases h4:j=4
        · subst j;rfl
        · have hs : projectionSpec M ν s j (v j) := by
            by_cases h2:j=2
            · subst j;exact hf
            · by_cases h3:j=3
              · subst j;exact ho
              · simpa [v,lowerStrs,h0,h1,h2,h3,h4] using projectionSpec_tail M ν s j a h2 h3 ha
          simp only [lowerView,h0,h1,h4,if_false]
          exact projection_bit_depth M ν μ s k j (v j) h hs i

theorem lowerVirtual_expand (M : Model) (HV : Satisfies M V0.Axiom)
    (p : Formula) (hp : noStringEquality p) (ν : NEnv M) (E Z Y : M.Str)
    (h : Eval M ν (lowerPhysical M E Z Y) (virtFormula lowerView 0 p)) :
    ∃ F O a : M.Str,Eval M ν (lowerStrs M E Z F O Y a) p := by
  obtain ⟨F,hF⟩:=acquire_projection M HV ν (lowerPhysical M E Z Y) 2
  obtain ⟨O,hO⟩:=acquire_projection M HV ν (lowerPhysical M E Z Y) 3
  obtain ⟨a,ha⟩:=acquire_projection M HV ν (lowerPhysical M E Z Y) 5
  exact ⟨F,O,a,(lowerVirtual_eval M p hp ν E Z Y F O a hF hO ha).mp h⟩

theorem named_matrix_los (G : AdviceSeed) (p : Formula)
    (q b n T l m E Z F O Y a : AProgram) :
    Eval (hull G) (lowerNums (hull G) (namedNum G q) (namedNum G b) (namedNum G n)
      (namedNum G T) (namedNum G l) (namedNum G m))
      (lowerStrs (hull G) (namedStr G E) (namedStr G Z) (namedStr G F)
        (namedStr G O) (namedStr G Y) (namedStr G a)) p ↔
    ∀ᶠ i in (U : Filter Nat),Eval listModel
      (lowerNums listModel (nr G q i) (nr G b i) (nr G n i) (nr G T i) (nr G l i) (nr G m i))
      (lowerStrs listModel (sr G E i) (sr G Z i) (sr G F i) (sr G O i) (sr G Y i) (sr G a i))
      p := by
  let ns : NR := fun j=>nr G (if j=0 then q else if j=1 then b else if j=2 then n else if j=3 then T else if j=4 then l else m)
  let ss : SR := fun j=>sr G (if j=0 then E else if j=1 then Z else if j=2 then F else if j=3 then O else if j=4 then Y else a)
  rw [actual_absolute]
  have hn : (emb G).nImage (lowerNums (hull G) (namedNum G q) (namedNum G b) (namedNum G n)
      (namedNum G T) (namedNum G l) (namedNum G m))=Nrep ns := by
    funext j
    by_cases hj:j<5
    · interval_cases j <;> rfl
    · simp [HullEmbedding.nImage,lowerNums,Nrep,ns,emb,namedNum,nDen,
        show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]
  have hs : (emb G).sImage (lowerStrs (hull G) (namedStr G E) (namedStr G Z) (namedStr G F)
      (namedStr G O) (namedStr G Y) (namedStr G a))=Srep ss := by
    funext j
    by_cases hj:j<5
    · interval_cases j <;> rfl
    · simp [HullEmbedding.sImage,lowerStrs,Srep,ss,emb,namedStr,sDen,
        show j ≠ 0 by omega,show j ≠ 1 by omega,show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]
  rw [hn,hs,bounded_los]
  constructor <;> intro he
  · apply he.mono
    intro i hi
    have hnn : natAt ns i = lowerNums stdModel (nr G q i) (nr G b i) (nr G n i) (nr G T i) (nr G l i) (nr G m i) := by
      funext j
      by_cases hj:j<5
      · interval_cases j <;> rfl
      · simp [natAt,ns,lowerNums,show j ≠ 0 by omega,show j ≠ 1 by omega,
          show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]
    have hss : strAt ss i = lowerStrs stdModel (sr G E i) (sr G Z i) (sr G F i) (sr G O i) (sr G Y i) (sr G a i) := by
      funext j
      by_cases hj:j<5
      · interval_cases j <;> rfl
      · simp [strAt,ss,lowerStrs,show j ≠ 0 by omega,show j ≠ 1 by omega,
          show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]
    rw [hnn,hss] at hi
    exact hi
  · apply he.mono
    intro i hi
    have hnn : natAt ns i = lowerNums stdModel (nr G q i) (nr G b i) (nr G n i) (nr G T i) (nr G l i) (nr G m i) := by
      funext j
      by_cases hj:j<5
      · interval_cases j <;> rfl
      · simp [natAt,ns,lowerNums,show j ≠ 0 by omega,show j ≠ 1 by omega,
          show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]
    have hss : strAt ss i = lowerStrs stdModel (sr G E i) (sr G Z i) (sr G F i) (sr G O i) (sr G Y i) (sr G a i) := by
      funext j
      by_cases hj:j<5
      · interval_cases j <;> rfl
      · simp [strAt,ss,lowerStrs,show j ≠ 0 by omega,show j ≠ 1 by omega,
          show j ≠ 2 by omega,show j ≠ 3 by omega,show j ≠ 4 by omega]
    rw [hnn,hss]
    exact hi

/-- Actual invalid table defaults to its frozen rejecting history.
The genuine Good pair and exact clock remain compulsory. -/
def invalidLowerRecord (d : Nat) : Formula :=
  .and ((eq dynT (clockE d dynN)) 0)
    (.and verifyingPair (.and (subBound (fun i=>.var (min i 3)) (fun i=>min i 2) invalidNativeTraceFormula)
      (.and outputRecord (.not outputSuccessful))))

def OriginalLower (d : Nat) : FullFormula :=
  lowerClosure d (.or (lowerProjectedBody d) (virtFormula lowerView 0 (invalidLowerRecord d)))

theorem invalidLower_noeq (d : Nat) : noStringEquality (invalidLowerRecord d) := by
  unfold invalidLowerRecord
  change True ∧ _
  repeat' constructor

theorem invalidLower_reject_legal (q b n T l m d : Nat) (E Z F O Y a : Bits) (C : Code)
    (hp : parseMarked .search E=some C) :
    ¬Eval listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a) (invalidLowerRecord d) := by
  intro h
  have hi := h.2.2.1
  rw [eval_subBound] at hi
  have hn : subNEnv listModel (lowerNums listModel q b n T l m) (lowerStrs listModel E Z F O Y a)
        (fun i=>.var (min i 3))=dynamicEnv q b n T := by
      funext i
      by_cases hi:i<3
      · interval_cases i <;> rfl
      · simp only [subNEnv,evalTerm]
        rw [Nat.min_eq_right (by omega : (3 : Nat) ≤ i)]
        simp [lowerNums,dynamicEnv,show i ≠ 0 by omega,show i ≠ 1 by omega,show i ≠ 2 by omega]
  have hs : subSEnv listModel (lowerStrs listModel E Z F O Y a) (fun i=>min i 2)=traceStrings E Z F := by
      funext i
      by_cases hi:i<2
      · interval_cases i <;> rfl
      · simp [subSEnv,lowerStrs,traceStrings,Nat.min_eq_right (by omega : (2 : Nat) ≤ i),show i ≠ 0 by omega,show i ≠ 1 by omega]
  rw [hn,hs] at hi
  have hbad := (invalidStatic_sem q b n T E Z F).mp hi.1
  rw [hp] at hbad
  exact Option.noConfusion hbad.2.1

theorem hull_invalid_reject_legal (G : AdviceSeed) (d : Nat) (E : AProgram)
    (hE : ∀ᶠ i in (U : Filter Nat),∃ C,parseMarked .search (sr G E i)=some C)
    (q b n T l m : (hull G).Num) (Z F O Y a : (hull G).Str) :
    ¬Eval (hull G) (lowerNums (hull G) q b n T l m) (lowerStrs (hull G) (namedStr G E) Z F O Y a)
      (invalidLowerRecord d) := by
  intro h
  have hrec : Eval (hull G) (lowerNums (hull G) (namedNum G (nName G q)) (namedNum G (nName G b))
      (namedNum G (nName G n)) (namedNum G (nName G T)) (namedNum G (nName G l)) (namedNum G (nName G m)))
    (lowerStrs (hull G) (namedStr G E) (namedStr G (sName G Z)) (namedStr G (sName G F))
      (namedStr G (sName G O)) (namedStr G (sName G Y)) (namedStr G (sName G a))) (invalidLowerRecord d) := by
    simpa only [namedNum_name,namedStr_name] using h
  have hh:=(named_matrix_los G (invalidLowerRecord d) _ _ _ _ _ _ _ _ _ _ _ _).mp hrec
  have hfalse:∀ᶠ i in (U : Filter Nat),False := (hE.and hh).mono fun i ⟨⟨C,hC⟩,hi⟩=>
    invalidLower_reject_legal _ _ _ _ _ _ d _ _ _ _ _ _ C hC hi
  exact hfalse.exists.choose_spec

theorem hull_refutes_original_lower (G : AdviceSeed) (t : Nat→Nat) (P : Nat→Nat→Nat→Nat)
    (L : Nat→Layout) (hL : ∀ i,L i=hardLayout (t i) (P i))
    (ht : ∀ᶠ i in (U : Filter Nat),3≤t i)
    (hP : ∀ᶠ i in (U : Filter Nat),∀ j<heightK (t i),∀ v<widthN (t i),P i j v<widthN (t i))
    (om : PathOmission G L) (d : Nat) (hd : 2≤d)
    (E h N k base : AProgram)
    (hE : ∀ᶠ i in (U : Filter Nat),sr G E i=marked (L i))
    (hm : ∀ᶠ i in (U : Filter Nat),nr G h i=(L i).h ∧ nr G N i=(L i).N ∧
      nr G k i=(L i).k ∧ nr G base i=pathBase (L i))
    (ν : NEnv (hull G)) (s : SEnv (hull G)) :
    ¬Holds (hull G) ν s (OriginalLower d) := by
  intro hold
  obtain ⟨Y,Z,m,l,T,n,b,q,_,hrec⟩:=(lowerClosure_sem _ _ _ ν s).mp hold (namedStr G E)
  rcases hrec with hlegal|hinvalid
  · obtain ⟨F,O,a,ha⟩:=lowerProjected_expand (hull G) (actual_satisfies_V0 G) d _ _ _ _ hlegal
    exact hull_refutes_record_at G t P L hL ht hP om d hd E h N k base hE hm
      ⟨a,Y,O,F,Z,m,l,T,n,b,q,ha⟩
  · obtain ⟨F,O,a,ha⟩:=lowerVirtual_expand (hull G) (actual_satisfies_V0 G) (invalidLowerRecord d)
      (invalidLower_noeq d) _ _ _ _ hinvalid
    have hvalid : ∀ᶠ i in (U : Filter Nat),∃ C,parseMarked .search (sr G E i)=some C :=
      (ht.and (hP.and hE)).mono fun i ⟨hi,hp,he⟩=>⟨code (L i),he.symm ▸ marked_valid (L i) (hL i ▸ hardLayout_fits (t i) hi (P i) hp)⟩
    exact hull_invalid_reject_legal G d E hvalid q b n T l m Z F O Y a ha

#print axioms lowerVirtual_eval
#print axioms lowerVirtual_expand
#print axioms named_matrix_los
#print axioms invalidLower_noeq
#print axioms invalidLower_reject_legal
#print axioms hull_invalid_reject_legal
#print axioms hull_refutes_original_lower
end
end PaperI.HardNative
