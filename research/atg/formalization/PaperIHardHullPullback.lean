import PaperIHardLowerSound
import PaperIIIModTheory

/-! Actual bounded Łoś for the literal legal-machine failure matrix.
All existential metadata, paired raw formula and histories are names in
the very same advice hull; no new string or external SAT witness is added. -/
namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native PaperI.NativeFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1000000
set_option linter.constructorNameAsVariable false

theorem namedNum_name (G : AdviceSeed) (x : (hull G).Num) :
    namedNum G (nName G x)=x := Subtype.ext (nName_den G x)
theorem namedStr_name (G : AdviceSeed) (x : (hull G).Str) :
    namedStr G (sName G x)=x := Subtype.ext (sName_den G x)

theorem named_lower_los (G : AdviceSeed) (d : Nat)
    (q b n T l m E Z F O Y a : AProgram) :
    Eval (hull G) (lowerNums (hull G) (namedNum G q) (namedNum G b) (namedNum G n)
      (namedNum G T) (namedNum G l) (namedNum G m))
      (lowerStrs (hull G) (namedStr G E) (namedStr G Z) (namedStr G F)
        (namedStr G O) (namedStr G Y) (namedStr G a)) (hardLowerRecord d) ↔
    ∀ᶠ i in (U : Filter Nat),Eval listModel
      (lowerNums listModel (nr G q i) (nr G b i) (nr G n i) (nr G T i) (nr G l i) (nr G m i))
      (lowerStrs listModel (sr G E i) (sr G Z i) (sr G F i) (sr G O i) (sr G Y i) (sr G a i))
      (hardLowerRecord d) := by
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

theorem marked_take_data (x : Bits) : (mark x).take x.length=x := by
  simp [mark]

/-- The actual same hull contradicts the entire legal failure matrix for
the distinguished hard code. Omissions are exactly the real named path
CNF outputs; no ambient hard witness is claimed to be represented. -/
theorem hull_refutes_expanded_lower (G : AdviceSeed) (t : Nat→Nat) (P : Nat→Nat→Nat→Nat)
    (L : Nat→Layout) (hL : ∀ i,L i=hardLayout (t i) (P i))
    (ht : ∀ᶠ i in (U : Filter Nat),3≤t i)
    (hP : ∀ᶠ i in (U : Filter Nat),∀ j<heightK (t i),∀ v<widthN (t i),P i j v<widthN (t i))
    (om : PathOmission G L) (d : Nat) (hd : 2≤d)
    (E h N k base : AProgram)
    (hE : ∀ᶠ i in (U : Filter Nat),sr G E i=marked (L i))
    (hm : ∀ᶠ i in (U : Filter Nat),nr G h i=(L i).h ∧ nr G N i=(L i).N ∧
      nr G k i=(L i).k ∧ nr G base i=pathBase (L i))
    (ν : NEnv (hull G)) (s : SEnv (hull G)) :
    ¬Holds (hull G) ν s (LowerExpanded d) := by
  intro hv
  obtain ⟨a,Y,O,F,Z,m,l,T,n,b,q,hrec⟩:=(LowerExpanded_sem _ d ν s).mp hv (namedStr G E)
  let qa:=nName G q; let ba:=nName G b; let na:=nName G n
  let Ta:=nName G T; let la:=nName G l; let ma:=nName G m
  let aa:=sName G a; let Ya:=sName G Y; let Oa:=sName G O
  let Fa:=sName G F; let Za:=sName G Z
  have hr : Eval (hull G)
      (lowerNums (hull G) (namedNum G qa) (namedNum G ba) (namedNum G na)
        (namedNum G Ta) (namedNum G la) (namedNum G ma))
      (lowerStrs (hull G) (namedStr G E) (namedStr G Za) (namedStr G Fa)
        (namedStr G Oa) (namedStr G Ya) (namedStr G aa)) (hardLowerRecord d) := by
    simpa only [qa,ba,na,Ta,la,ma,aa,Ya,Oa,Fa,Za,namedNum_name,namedStr_name] using hrec
  have hr' := (named_lower_los G d qa ba na Ta la ma E Za Fa Oa Ya aa).mp hr
  let f : Nat→Bits := fun i=>(sr G Fa i).take (nr G na i)
  let w : Nat→Bits := fun i=>(sr G aa i).take ((sr G aa i).length-1)
  have hfull : ∀ᶠ i in (U : Filter Nat),
      (nr G qa i=(L i).q ∧ nr G ba i=width (L i).q ∧ nr G na i=(f i).length ∧
        nr G Ta i=((f i).length+2)^d) ∧
      verify (mark (f i)) (mark (w i))=true ∧
      checkPackedTrace .search (marked (L i)) (mark (f i)) (((f i).length+2)^d) (sr G Za i)=true ∧
      failedAt (L i) (f i) (((f i).length+2)^d) := by
    apply (ht.and (hP.and (hE.and hr'))).mono
    rintro i ⟨ht',hp',hE',hr'⟩
    have HF : Fits (L i) := hL i ▸ hardLayout_fits (t i) ht' (P i) hp'
    rw [hE'] at hr'
    obtain ⟨hq,hb,f',w',hF,hA,hn,hT,hV,hCheck,hFail⟩ :=
      hardLowerRecord_sound (L i) HF _ _ _ _ _ _ d _ _ _ _ _ hr'
    have hf':f i=f' := by
      unfold f; rw [hF,hn,marked_take_data]
    have hw':w i=w' := by
      unfold w;rw [hA];simp [mark]
    rw [hf',hw']
    exact ⟨⟨hq,hb,hn,hT⟩,hV,hT ▸ hCheck,hT ▸ hFail⟩
  have hm' : ∀ᶠ i in (U : Filter Nat),nr G qa i=(L i).q ∧ nr G ba i=width (L i).q ∧
      nr G na i=(f i).length ∧ nr G Ta i=((f i).length+2)^d ∧
      nr G h i=(L i).h ∧ nr G N i=(L i).N ∧ nr G k i=(L i).k ∧
      nr G base i=pathBase (L i) := (hfull.and hm).mono (by
    rintro i ⟨⟨⟨hq,hb,hn,hT⟩,_⟩,hH,hN,hk,hbase⟩
    exact ⟨hq,hb,hn,hT,hH,hN,hk,hbase⟩)
  exact actual_no_named_failure G t P L hL ht hP om d hd qa ba na Ta h N k base Za f w hm'
    (hfull.mono fun i hi=>hi.2)

#print axioms namedNum_name
#print axioms namedStr_name
#print axioms named_lower_los
#print axioms marked_take_data
#print axioms hull_refutes_expanded_lower
end
end PaperI.HardNative
