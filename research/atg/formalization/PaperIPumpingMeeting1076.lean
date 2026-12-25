import PaperIPumpingPartition1075

/-! Actual bounded least meeting selection on two supplied parent histories.
No external unbounded path or standard-model well ordering is used. -/
namespace ATG.PaperIPumpingMeeting1076
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperI.RelDFA ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingLarger1075
open ATG.PaperIPumpingParent1075 ATG.PaperIPumpingAncestry1075
open ATGPaperIIICNBarePow

def leastAt (p : Formula) : Formula :=
  .implies p (.someLE (.var 0) (.and
    (subBound (fun i=>.var (if i=0 then 0 else i+1)) id p)
    (.allLE (.var 0) (.implies (V0.lt (.var 0) (.var 1))
      (.not (subBound (fun i=>.var (if i=0 then 0 else i+2)) id p))))))

theorem least_sem (M : Model) (p : Formula) (ns : NEnv M) (ss : SEnv M) (y : M.Num) :
    Eval M (push y ns) ss (leastAt p)  ↔ 
      (Eval M (push y ns) ss p → ∃ t,M.le t y ∧ Eval M (push t ns) ss p ∧
        ∀ j,strict M j t → ¬Eval M (push j ns) ss p) := by
  have h1 (t : M.Num) : subNEnv M (push t (push y ns)) ss
      (fun i=>.var (if i=0 then 0 else i+1))=push t ns := by
    funext k; cases k <;> rfl
  have h2 (t j : M.Num) : subNEnv M (push j (push t (push y ns))) ss
      (fun i=>.var (if i=0 then 0 else i+2))=push j ns := by
    funext k; cases k <;> rfl
  simp only [leastAt,Eval,V0.lt,evalTerm,push,eval_subBound,h1,h2]
  constructor
  · intro H hy
    obtain ⟨t,ht,hp,hh⟩ := H hy
    exact ⟨t,ht,hp,fun j hj=>hh j hj.1 hj⟩
  · intro H hy
    obtain ⟨t,ht,hp,hh⟩ := H hy
    exact ⟨t,ht,hp,fun j _ hj=>hh j hj⟩

theorem bounded_least (M : Model) (HV : Satisfies M V0.Axiom) (ns : NEnv M) (ss : SEnv M)
    (p : Formula) (y : M.Num) (hy : Eval M (push y ns) ss p) :
    ∃ t,M.le t y ∧ Eval M (push t ns) ss p ∧ ∀ j,strict M j t  →  ¬Eval M (push j ns) ss p := by
  let F:=basic_facts M HV ss
  have h := strong_induction F HV ss (leastAt p) ns y (by
    intro t IH
    apply (least_sem M p ns ss t).mpr
    intro ht
    by_cases he : ∃ j,strict M j t ∧ Eval M (push j ns) ss p
    · obtain ⟨j,hj,hP⟩ := he
      obtain ⟨u,hu,hU,hMin⟩ := (least_sem M p ns ss j).mp (IH j hj) hP
      exact ⟨u,le_trans F HV ss _ _ _ hu hj.1,hU,hMin⟩
    · exact ⟨t,le_refl F _,ht,fun j hj hP=>he ⟨j,hj,hP⟩⟩)
  exact (least_sem M p ns ss y).mp h hy

def MeetAt (M : Model) (N h : M.Num) (A B : M.Str) (t : M.Num) : Prop :=
  ∃ s,M.le s h ∧ ∃ v,strict M v N ∧ row M N t v A ∧ row M N s v B
def meetingFormula : Formula :=
  (existsN (free 2) fun s=>existsN (free 1) fun v=>
    and (lt v (free 1)) (and (atRow (free 1) (free 0) v 0)
      (atRow (free 1) s v 1))) 0
def meetEnv (M : Model) (N h : M.Num) : NEnv M := push N (fun _=>h)
def meetStr (M : Model) (A B : M.Str) : SEnv M := fun i=>if i=0 then A else B

theorem meeting_sem (M : Model) (N h t : M.Num) (A B : M.Str) :
    Eval M (push t (meetEnv M N h)) (meetStr M A B) meetingFormula  ↔  MeetAt M N h A B t := by
  simp only [meetingFormula,MeetAt,meetEnv,meetStr,existsN,PaperI.NativeFormula.and,lt,atRow,addr,row,
    free,add,mul,bit,Eval,evalTerm,push,strict,if_true,if_false,Nat.one_ne_zero]
  constructor
  · rintro ⟨s,hs,v,_,hv,hA,hB⟩; exact ⟨s,hs,v,hv,hA,hB⟩
  · rintro ⟨s,hs,v,hv,hA,hB⟩; exact ⟨s,hs,v,hv.1,hv,hA,hB⟩

def hitFormula : Formula := (atRow (free 1) (free 0) (free 2) 0) 0
theorem hit_sem (M : Model) (N v s : M.Num) (B : M.Str) :
    Eval M (push s (push N (fun _=>v))) (fun _=>B) hitFormula  ↔  row M N s v B := by
  rfl

/-- Select the first A-row having any B match, then the first B-row
matching that same actual vertex. All quantifiers are bounded. -/
theorem first_meeting (M : Model) (HV : Satisfies M V0.Axiom)
    (N h : M.Num) (A B : M.Str)
    (hMeet : MeetAt M N h A B h) :
    ∃ t s v,M.le t h∧M.le s h∧strict M v N∧row M N t v A∧row M N s v B∧
      (∀ i,strict M i t → ¬MeetAt M N h A B i)∧
      ∀ i,strict M i s → ¬row M N i v B := by
  let F:=basic_facts M HV (meetStr M A B)
  obtain ⟨t,ht,hp,hMin⟩ := bounded_least M HV (meetEnv M N h) (meetStr M A B)
    meetingFormula h ((meeting_sem M N h h A B).mpr hMeet)
  obtain ⟨s,hs,v,hv,hA,hB⟩ := (meeting_sem M N h t A B).mp hp
  obtain ⟨s',hs',hB',hMinB⟩ := bounded_least M HV (push N (fun _=>v)) (fun _=>B)
    hitFormula s ((hit_sem M N v s B).mpr hB)
  exact ⟨t,s',v,ht,le_trans F HV (meetStr M A B) _ _ _ hs' hs,hv,hA,
    (hit_sem M N v s' B).mp hB',
    fun i hi hm=>hMin i hi ((meeting_sem M N h i A B).mpr hm),
    fun i hi h=>hMinB i hi ((hit_sem M N v i B).mpr h)⟩

#print axioms least_sem
#print axioms bounded_least
#print axioms meeting_sem
#print axioms hit_sem
#print axioms first_meeting
end ATG.PaperIPumpingMeeting1076
