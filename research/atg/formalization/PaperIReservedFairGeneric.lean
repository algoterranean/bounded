import PaperIAppointmentFair

/-! A finite numeric metadata pfx is retained verbatim while the
genuine ambient terminal selection schedule appends only appointed
numbers. Uniform finite avoidance across all bounded advice vectors is
preserved by the fixed pfx and finite support. -/
namespace PaperI.HardNative
open PaperI.Native PaperI.NativeFormula PaperI.TerminalAmbient PaperI.AppointmentFair
open ATG.NonstandardArithmetic Filter
noncomputable section
def combineAdvice (pfx : List Nat) (a : Nat→Nat) (j : Nat) : Nat :=
  if j<pfx.length then pfx.getD j 0 else a (j-pfx.length)

theorem combineAdvice_bounded (r : Nat) (P : List Nat) (a : Nat→Nat)
    (hP : ∀ j,P.getD j 0≤r) (ha : ∀ j,a j≤r) :
    ∀ j,combineAdvice P a j≤r := by
  intro j
  unfold combineAdvice
  split
  · exact hP _
  · exact ha _

theorem combineAdvice_append (P a : List Nat) (j : Nat) :
    combineAdvice P (fun k=>a.getD k 0) j=(P++a).getD j 0 := by
  unfold combineAdvice
  by_cases hj:j<P.length
  · simp [hj,List.getD_eq_getElem?_getD,List.getElem?_append_left]
  · rw [if_neg hj]
    simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (by omega : P.length≤j)]

theorem combineAdvice_take (P a : List Nat) (k j : Nat) (hj:j<k) :
    combineAdvice P (fun i=>(a.take k).getD i 0) j =
      combineAdvice P (fun i=>a.getD i 0) j := by
  unfold combineAdvice
  split
  · rfl
  · have hh:j-P.length<k := by omega
    simp [List.getD_eq_getElem?_getD,List.getElem?_take_of_lt hh]


theorem fair_with_metadata {X : Type} (budget T : X→Nat) (metadata : X→List Nat)
    (support : Nat→Nat) (eval : Nat→X→(Nat→Nat)→Bits)
    (hfinite : ∀ j x a b,(∀ k<support j,a k=b k)→eval j x a=eval j x b)
    (C : X→Nat→Bits) (Avoid : X→Bits→Prop)
    (hmeta : ∀ x j,(metadata x).getD j 0≤T x)
    (hf : ∀ k,∃ x,k≤budget x∧∀ a : Nat→Nat,(∀ j,a j≤T x)→∀ j<k,Avoid x (eval j x a)) :
    ∃ x : Nat→X,∃ ts : Nat→List Nat,
      (∀ i,i≤budget (x i)) ∧ (∀ i,(ts i).length=i) ∧ (∀ i j,(ts i).getD j 0≤T (x i)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),Avoid (x i)
        (eval j (x i) (combineAdvice (metadata (x i)) (fun k=>(ts i).getD k 0)))) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),
        PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel
          (eval j (x i) (combineAdvice (metadata (x i)) (fun k=>(ts i).getD k 0))) (C (x i) a))
        (T (x i)) ((ts i).getD (slot support j) 0)) := by
  let Ev (j : Nat) (x : X) (a : List Nat) :=
    eval j x (combineAdvice (metadata x) (fun k=>a.getD k 0))
  let Av (j : Nat) (x : X) (a : Nat→Nat) :=
    Avoid x (eval j x (combineAdvice (metadata x) a))
  have hf' : ∀ k,∃ x,k≤budget x∧∀ a : Nat→Nat,(∀ j,a j≤T x)→∀ j<k,Av j x a := by
    intro k
    obtain ⟨x,hx,hh⟩:=hf k
    exact ⟨x,hx,fun a ha j hj=>hh _ (combineAdvice_bounded _ _ _ (hmeta x) ha) j hj⟩
  obtain ⟨x,ts,hx,hl,hb,ha,hs⟩:=fair_simultaneous_seed budget T support Ev [] C Av hf'
  refine ⟨x,ts,hx,hl,hb,ha,?_⟩
  intro j
  apply (hs j).mono
  intro i hi
  have he : Ev j (x i) ((ts i).take (support j))=
      eval j (x i) (combineAdvice (metadata (x i)) (fun k=>(ts i).getD k 0)) := by
    unfold Ev
    exact hfinite j (x i) _ _ (fun k hk=>combineAdvice_take _ _ _ _ hk)
  rw [he] at hi
  exact hi

#print axioms combineAdvice_bounded
#print axioms combineAdvice_append
#print axioms combineAdvice_take
#print axioms fair_with_metadata
end
end PaperI.HardNative
