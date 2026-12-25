import PaperITerminalAmbient

/-! Simultaneous finite appointment and omission seed construction.
Avoidance is still an explicit input: the theorem discharges countably
many genuine terminal appointment selections without assuming
efficient boundary selection, conditional on uniform finite omission. -/
namespace PaperI.AppointmentSeed
open ATG.TwoSorted ATG.NonstandardArithmetic ATG.NonstandardStrings Filter
open PaperI.Native PaperI.NativeFormula PaperI.TerminalAmbient
noncomputable section

/-- Actual YES tests for arbitrary candidate terms evaluated using
only already appointed numbers. C is the literal prefix CNF family
when instantiated with the compiler. No certificate is assumed present. -/
def Sched {X : Type} (T : X→Nat) (E : Nat→X→List Nat→Bits)
    (C : X→Nat→Bits) (x : X) (ts : List Nat) (j : Nat) :=
  PaperI.TerminalAmbient.Selected listModel (fun a=>Yes listModel (E j x (ts.take j)) (C x a))
    (T x) (ts.getD j 0)

theorem finite_schedule {X : Type} (T : X→Nat) (E : Nat→X→List Nat→Bits)
    (C : X→Nat→Bits) (x : X) (k : Nat) :
    ∃ ts : List Nat, ts.length=k ∧ (∀ t∈ts,t≤T x) ∧
      ∀ j<k,Sched T E C x ts j := by
  let Y (xs : List Nat) (a : Nat) :=
    Yes listModel (E xs.length x xs) (C x a)
  obtain ⟨ts,hlen,hbound,hs⟩ := PaperI.finite_appointments (T x) Y k
  refine ⟨ts,hlen,hbound,?_⟩
  intro j hj
  obtain ⟨t,ht,hsel⟩ := hs j hj
  have hget : ts.getD j 0=t := by simp [List.getD_eq_getElem?_getD,ht]
  have hlen' : (ts.take j).length=j := by simp [hlen,Nat.min_eq_left (by omega : j≤k)]
  unfold Sched
  rw [hget]
  simp only [Y,hlen'] at hsel
  rcases hsel with h|h|h
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨t-1,by change t-1+1=t;omega,h.2.1,h.2.2⟩)

/-- Diagonal construction of a concrete sequence with all omissions and
appointments, eventually, using finite avoidance uniform over the
entire bounded appointment list. A later hull can name these coordinate
number sequences; no arbitrary string advice or selection circuit is
introduced by this construction. -/
theorem simultaneous_seed {X : Type} (budget T : X→Nat)
    (E : Nat→X→List Nat→Bits) (C : X→Nat→Bits)
    (Avoid : Nat→X→(Nat→Nat)→Prop)
    (hf : ∀ k,∃ x, k≤budget x ∧ ∀ a : Nat→Nat, (∀ j,a j≤T x)→∀ j<k,Avoid j x a) :
    ∃ x : Nat→X,∃ ts : Nat→List Nat,
      (∀ i, i≤budget (x i)) ∧
      (∀ i,(ts i).length=i) ∧
      (∀ i j,(ts i).getD j 0≤T (x i)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat), Avoid j (x i) (fun m=>(ts i).getD m 0)) ∧
      (∀ j,∀ᶠ i in (U : Filter Nat),Sched T E C (x i) (ts i) j) := by
  classical
  let x i := Classical.choose (hf i)
  let ts i := Classical.choose (finite_schedule T E C (x i) i)
  have hts i := Classical.choose_spec (finite_schedule T E C (x i) i)
  have hxs i := Classical.choose_spec (hf i)
  have hb i j : (ts i).getD j 0≤T (x i) := by
    by_cases h:j<(ts i).length
    · exact (hts i).2.1 _ (getD_mem h)
    · simp [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : (ts i).length≤j)]
  refine ⟨x,ts,fun i=>(hxs i).1,fun i=>(hts i).1,hb,?_ ,?_⟩
  · intro j
    exact (eventually_above j).mono (fun i hi=>(hxs i).2 _ (hb i) j hi)
  · intro j
    exact (eventually_above j).mono (fun i hi=>(hts i).2.2 j hi)

/-- Actual ambient disjunction for the four represented coordinate
inputs. This portable form does not presume an arbitrary ambient C
function or a definition of C on nonrepresented indices. -/
def AmbientSelected (E : ambient.Str) (C0 CT Cu Ct : ambient.Str)
    (T t u : ambient.Num) : Prop :=
  (t=ambient.zero ∧ ¬Yes ambient E C0) ∨
  (t=T ∧ Yes ambient E CT) ∨
  (ambient.add u ambient.one=t ∧ ambient.le t T ∧ Yes ambient E Cu ∧ ¬Yes ambient E Ct)

theorem selected_los (E : Nat→Bits) (C : Nat→Nat→Bits) (T t : Nat→Nat)
    (h : ∀ᶠ i in (U : Filter Nat),
      PaperI.TerminalAmbient.Selected listModel (fun j=>Yes listModel (E i) (C i j)) (T i) (t i)) :
    AmbientSelected (ofStrings E) (ofStrings fun i=>C i 0) (ofStrings fun i=>C i (T i))
      (ofStrings fun i=>C i (t i-1)) (ofStrings fun i=>C i (t i))
      (ofSeq T) (ofSeq t) (ofSeq fun i=>t i-1) := by
  unfold PaperI.TerminalAmbient.Selected at h
  rw [Ultrafilter.eventually_or] at h
  rcases h with h|h
  · apply Or.inl
    exact ⟨(seq_eq t (fun _=>0)).mpr (h.mono fun _ hi=>hi.1),
      fun hy=>(Ultrafilter.eventually_not.mp (h.mono fun _ hi=>hi.2))
        ((ambient_yes_los E _).mp hy)⟩
  · rw [Ultrafilter.eventually_or] at h
    rcases h with h|h
    · exact Or.inr (Or.inl ⟨(seq_eq t T).mpr (h.mono fun _ hi=>hi.1),
        (ambient_yes_los E _).mpr (h.mono fun _ hi=>hi.2)⟩)
    · have h' : ∀ᶠ i in (U : Filter Nat), (t i-1)+1=t i ∧ t i≤T i ∧
          Yes listModel (E i) (C i (t i-1)) ∧ ¬Yes listModel (E i) (C i (t i)) := h.mono (by
        rintro i ⟨u,hu,ht,hy,hn⟩
        change (show Nat from u)+1=t i at hu
        have hu' : (show Nat from u)=t i-1 := by omega
        exact ⟨by omega,ht,hu' ▸ hy,hn⟩)
      apply Or.inr; apply Or.inr
      refine ⟨?_,(leM_seq t T).mpr (h'.mono fun _ hi=>hi.2.1),
        (ambient_yes_los E _).mpr (h'.mono fun _ hi=>hi.2.2.1),?_⟩
      · change addM (ofSeq fun i=>t i-1) (ofSeq fun _=>1)=ofSeq t
        rw [addM_seq]
        exact (seq_eq _ _).mpr (h'.mono fun _ hi=>hi.1)
      · exact fun hy=>(Ultrafilter.eventually_not.mp (h'.mono fun _ hi=>hi.2.2.2))
          ((ambient_yes_los E _).mp hy)

#print axioms finite_schedule
#print axioms simultaneous_seed
#print axioms selected_los
end
end PaperI.AppointmentSeed
