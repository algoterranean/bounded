import PaperIHardProjectedSentence

namespace PaperI.HardNative
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open ATG.PaperII ATG.PaperII.RawParser PaperI.Native PaperI.NativeFormula
open ATG.GuardedAdviceHull ATG.GuardedAdvicePrograms
open ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
noncomputable section
set_option maxHeartbeats 1500000
set_option linter.constructorNameAsVariable false

theorem hull_refutes_record_at (G : AdviceSeed) (t : Nat→Nat) (P : Nat→Nat→Nat→Nat)
    (L : Nat→Layout) (hL : ∀ i,L i=hardLayout (t i) (P i))
    (ht : ∀ᶠ i in (U : Filter Nat),3≤t i)
    (hP : ∀ᶠ i in (U : Filter Nat),∀ j<heightK (t i),∀ v<widthN (t i),P i j v<widthN (t i))
    (om : PathOmission G L) (d : Nat) (hd : 2≤d)
    (E h N k base : AProgram)
    (hE : ∀ᶠ i in (U : Filter Nat),sr G E i=marked (L i))
    (hm : ∀ᶠ i in (U : Filter Nat),nr G h i=(L i).h ∧ nr G N i=(L i).N ∧
      nr G k i=(L i).k ∧ nr G base i=pathBase (L i))
    : ¬∃ a Y O F Z : (hull G).Str,∃ m l T n b q : (hull G).Num,
      Eval (hull G) (lowerNums (hull G) q b n T l m)
        (lowerStrs (hull G) (namedStr G E) Z F O Y a) (hardLowerRecord d) := by
  rintro ⟨a,Y,O,F,Z,m,l,T,n,b,q,hrec⟩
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

#print axioms hull_refutes_record_at
end
end PaperI.HardNative
