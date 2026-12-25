import PaperIHorizonCanonical1072

namespace ATG.PaperIHorizonMarked1072
open ATG.NonstandardArithmetic ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.PaperIHorizonCut1072 ATG.PaperIHorizonCanonical1072 Filter
open ATG.TwoSorted
noncomputable section
set_option maxHeartbeats 1200000

def mark (w:List Bool):List Bool:=w++[true]
theorem mark_canon (w:List Bool):Canon (mark w):=Or.inr (by simp [mark])
theorem mark_dropLast (w:List Bool)(hc:Canon w)(hne:w≠[]):mark w.dropLast=w :=
  List.dropLast_append_getLast? true (hc.resolve_left hne)

def Marked {b:Base}(w:CWord b):Prop := Len w.val≠standard 0

def cwRep {b:Base}(w:CWord b):Nat→List Bool:=Classical.choose (Quotient.exists_rep w.val)
theorem cwRep_exact {b:Base}(w:CWord b):ofStrings (cwRep w)=w.val:=Classical.choose_spec (Quotient.exists_rep w.val)

theorem marked_coords {b:Base}(w:CWord b):Marked w ↔ ∀ᶠ i in (U:Filter Nat),(cwRep w i)≠[] := by
  unfold Marked
  rw [←cwRep_exact w]
  change ¬ofSeq (fun i=>(cwRep w i).length)=ofSeq (fun _=>0) ↔ _
  rw [seq_eq,←Ultrafilter.eventually_not]
  exact Filter.eventually_congr (Filter.Eventually.of_forall fun i=>by simp)

def markWord {b:Base}(w:Word b):CWord b :=
  ⟨ofStrings (fun i=>mark (wr w i)),
    (canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>mark_canon _),
    by change RN b (fun i=>(mark (wr w i)).length)
       simpa [mark] using rn_add (wr_ret w) (rn_const b 1)⟩

theorem markWord_marked {b:Base}(w:Word b):Marked (markWord w) := by
  intro h
  change ofSeq (fun i=>(mark (wr w i)).length)=ofSeq (fun _=>0) at h
  have he:=Quotient.exact h
  have hh:∀ᶠ i in (U:Filter Nat),False:=he.mono fun i h=>by simp [mark] at h
  exact Filter.eventually_const.mp hh

def unmarkWord {b:Base}(w:CWord b):Word b :=
  mkWord (fun i=>(cwRep w i).dropLast) (by
    have hr:RN b (fun i=>(cwRep w i).length):=by
      change At b (Len (ofStrings (cwRep w)));rw [cwRep_exact];exact w.property.2
    exact rn_mono hr (Filter.Eventually.of_forall fun i=>by simp))

theorem mark_unmark {b:Base}(w:CWord b)(h:Marked w):markWord (unmarkWord w)=w := by
  apply Subtype.ext
  change ofStrings (fun i=>mark (wr (unmarkWord w) i))=w.val
  rw [←cwRep_exact w,str_seq_eq]
  have he:=wr_mk (fun i=>(cwRep w i).dropLast) (unmarkWord w).property
  have hc:∀ᶠ i in (U:Filter Nat),Canon (cwRep w i):=(canonS_rep _).mp (cwRep_exact w ▸ w.property.1)
  exact ((he.and hc).and (marked_coords w |>.mp h)).mono fun i hi=>by
    change mark (wr (mkWord (fun i=>(cwRep w i).dropLast) (unmarkWord w).property) i)=cwRep w i
    rw [hi.1.1]
    exact mark_dropLast _ hi.1.2 hi.2

theorem unmark_mark {b:Base}(w:Word b):unmarkWord (markWord w)=w := by
  apply Subtype.ext
  change ofStrings (fun i=>(cwRep (markWord w) i).dropLast)=w.val
  rw [←wr_exact w,str_seq_eq]
  have he:∀ᶠ i in (U:Filter Nat),cwRep (markWord w) i=mark (wr w i):=Quotient.exact (cwRep_exact (markWord w))
  exact he.mono fun i hi=>by rw [hi];simp [mark]

theorem mark_surjective {b:Base}(w:CWord b)(h:Marked w):∃ x:Word b,markWord x=w:=
  ⟨unmarkWord w,mark_unmark w h⟩
theorem mark_injective {b:Base}:Function.Injective (@markWord b):=fun a c h=>by
  have he:=congrArg unmarkWord h
  rwa [unmark_mark,unmark_mark] at he

theorem marked_eval {b:Base}(w:CWord b)(j:Nat)(n:NEnv (canonical b))(s:SEnv (canonical b))(hs:s j=w):
    Eval (canonical b) n s (.not (.eq (.length j) .zero)) ↔ Marked w := by
  change (canonical b).length (s j)≠(canonical b).zero ↔ _
  rw [hs]
  change (⟨Len w.val,w.property.2⟩ : Num b)≠mkNum (fun _=>0) (rn_const b 0) ↔ _
  exact not_congr ⟨fun h=>congrArg Subtype.val h,fun h=>Subtype.ext h⟩

#print axioms markWord_marked
#print axioms mark_unmark
#print axioms unmark_mark
#print axioms mark_surjective
#print axioms marked_eval
end
end ATG.PaperIHorizonMarked1072
