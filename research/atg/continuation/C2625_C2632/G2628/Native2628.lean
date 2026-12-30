import PaperII
import Game2628
namespace ATG.G2628.Native
open ATG.PaperII
open ATG.PaperII.Selector (width_le literal_lt_width bodyTrue semantic_iff)
def units (w : Word) : CNF :=
  (List.range w.length).map fun i => [⟨w.length+1+i,(w[i]?).getD false⟩]
def exclude (w : Word) : List Literal :=
  ⟨0,false⟩::(List.range w.length).map (fun i=>⟨i+1,!(w[i]?).getD false⟩)
def pad (j : Nat) : List Literal := [⟨j,true⟩,⟨j,false⟩]
def formula (w : Word) : CNF := units w ++ [exclude w,pad (2*w.length)]
theorem width (w : Word) : formulaWidth (formula w)=2*w.length+1 := by
  apply Nat.le_antisymm
  · apply width_le
    intro c hc l hl
    simp only [formula,List.mem_append,List.mem_cons,List.mem_nil_iff,or_false] at hc
    rcases hc with hu|he|hp
    · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hu
      have h := List.mem_range.mp hi
      simp at hl
      subst l
      simp;omega
    · subst c
      simp only [exclude,List.mem_cons,List.mem_map] at hl
      rcases hl with hh|⟨i,hi,rfl⟩
      · subst l;simp
      · have hh:=List.mem_range.mp hi
        simp;omega
    · subst c
      simp only [pad,List.mem_cons,List.mem_nil_iff,or_false] at hl
      rcases hl with rfl|rfl <;> simp
  · have h:=literal_lt_width (show pad (2*w.length)∈formula w by simp [formula])
      (show (⟨2*w.length,true⟩:Literal)∈pad (2*w.length) by simp [pad])
    change 2*w.length<formulaWidth (formula w) at h
    omega
theorem verify_enc (f : CNF) (a : Word) :
    RawParser.verify (encodeCNF f) (a++[true])=semanticVerify f a := by
  unfold RawParser.verify
  rw [RawParser.parse_complete f,(RawParser.stripMarker_iff _ _).mpr rfl]
theorem lit_match (a : Word) (i : Nat) (b : Bool) :
    litTrue a ⟨i,b⟩=true ↔ a[i]?=some b := by
  unfold litTrue
  simp only
  cases h:a[i]? <;> simp [h]
theorem pad_holds (a : Word) (j : Nat) (h:j<a.length) :
    ∃ l∈pad j,litTrue a l=true := by
  let b:=a[j]
  refine ⟨⟨j,b⟩,?_,(lit_match _ _ _).mpr ?_⟩
  · cases b <;> simp [pad]
  · exact List.getElem?_eq_getElem h
theorem units_project (w x z : Word) (hx:x.length=w.length+1)
    (hz:z.length=w.length) (h : bodyTrue (formula w) (x++z)) : z=w := by
  apply List.ext_getElem hz
  intro i hi hw
  have hc : [⟨w.length+1+i,(w[i]?).getD false⟩]∈formula w := by
    apply List.mem_append.mpr
    left
    exact List.mem_map.mpr ⟨i,List.mem_range.mpr hw,rfl⟩
  obtain ⟨l,hl,hv⟩:=h _ hc
  simp at hl;subst l
  have hget: (x++z)[w.length+1+i]?=some ((w[i]?).getD false):=(lit_match _ _ _).mp hv
  rw [←hx,List.getElem?_append_right (by omega),show x.length+i-x.length=i by omega] at hget
  rw [List.getElem?_eq_getElem hw,List.getElem?_eq_getElem hi] at hget
  simpa using hget
theorem units_hold (w x : Word) (hx:x.length=w.length+1) :
    bodyTrue (units w) (x++w) := by
  intro c hc
  obtain ⟨i,hi,rfl⟩:=List.mem_map.mp hc
  have hw:=List.mem_range.mp hi
  refine ⟨⟨w.length+1+i,(w[i]?).getD false⟩,by simp,(lit_match _ _ _).mpr ?_⟩
  rw [←hx,List.getElem?_append_right (by omega),show x.length+i-x.length=i by omega]
  simp [List.getElem?_eq_getElem hw]
theorem first_exact (w z : Word) (hz:z.length=w.length) :
    RawParser.verify (encodeCNF (formula w)) ((first w.length++z)++[true])=true ↔ z=w := by
  rw [verify_enc,semantic_iff,width]
  have hx:(first w.length).length=w.length+1:=by simp [first]
  constructor
  · intro h
    exact units_project w _ z hx hz h.2
  · intro h
    subst z
    constructor
    · simp [hx];omega
    · intro c hc
      rcases List.mem_append.mp hc with hu|hr
      · exact units_hold w _ hx c hu
      · simp at hr
        rcases hr with rfl|rfl
        · refine ⟨⟨0,false⟩,by simp [exclude],(lit_match _ _ _).mpr ?_⟩
          simp [first,List.replicate_succ]
        · exact pad_holds _ _ (by simp [hx];omega)
theorem second_false (w z : Word) (hz:z.length=w.length) :
    RawParser.verify (encodeCNF (formula w)) (((true::w)++z)++[true])=false := by
  cases hh:RawParser.verify (encodeCNF (formula w)) (((true::w)++z)++[true])
  · rfl
  rw [verify_enc,semantic_iff] at hh
  obtain ⟨l,hl,hv⟩:=hh.2 (exclude w) (by simp [formula])
  rcases List.mem_cons.mp hl with rfl|ht
  · have h: ((true::w)++z)[0]?=some false:=(lit_match _ _ _).mp hv
    simp at h
  · obtain ⟨i,hi,rfl⟩:=List.mem_map.mp ht
    have hw:=List.mem_range.mp hi
    have hget: ((true::w)++z)[i+1]?=some (!(w[i]?).getD false):=(lit_match _ _ _).mp hv
    rw [List.getElem?_append_left (by simp;omega)] at hget
    simp [List.getElem?_eq_getElem hw] at hget
#print axioms width
#print axioms first_exact
#print axioms second_false
end ATG.G2628.Native
namespace ATG.G2628.Native
open ATG.PaperII
open ATG.PaperII.Selector (bodyTrue semantic_iff)
theorem native_witness_length (w x z : Word) (hx:x.length=w.length+1)
    (h:RawParser.verify (encodeCNF (formula w)) ((x++z)++[true])=true) :
    z.length=w.length := by
  rw [verify_enc,semantic_iff,width] at h
  simp at h
  omega
theorem first_exact_all (w z : Word) :
    RawParser.verify (encodeCNF (formula w)) ((first w.length++z)++[true])=true ↔ z=w := by
  constructor
  · intro h
    have hz:=native_witness_length w _ z (by simp [first]) h
    exact (first_exact w z hz).mp h
  · intro h
    subst z
    exact (first_exact w w rfl).mpr rfl
theorem second_false_all (w z : Word) :
    RawParser.verify (encodeCNF (formula w)) (((true::w)++z)++[true])=false := by
  by_cases hz:z.length=w.length
  · exact second_false w z hz
  · cases hh:RawParser.verify (encodeCNF (formula w)) (((true::w)++z)++[true])
    · rfl
    · exact False.elim (hz (native_witness_length w _ z (by simp) hh))
#print axioms first_exact_all
#print axioms second_false_all
end ATG.G2628.Native
namespace ATG.G2628.Native
open ATG.PaperII
/-- Circuit input x is ignored; its witness check is exactly historical raw
Val on the supplied marked assignment. The physical fan-in-two circuit
realization is performed by the ordinary literal CNF gate compiler. -/
def rawCheck (f : Word) (_x z : Word) := RawParser.verify f (z++[true])
theorem arbitrary_row_teacher (c : Word→Word→Bool) (f x u z : Word)
    (hc:c x u=true) :
    reply c (rawCheck f) x u z ↔ RawParser.verify f (z++[true])=true := by
  simp [reply,rawCheck,hc]
theorem arbitrary_row_positive (c : Word→Word→Bool) (f x u : Word)
    (hc:c x u=true) :
    (∃ z,reply c (rawCheck f) x u z) ↔
      ∃ z,RawParser.verify f (z++[true])=true :=
  ⟨fun ⟨z,h⟩=>⟨z,(arbitrary_row_teacher c f x u z hc).mp h⟩,
    fun ⟨z,h⟩=>⟨z,(arbitrary_row_teacher c f x u z hc).mpr h⟩⟩
theorem arbitrary_reply_paid (c : Word→Word→Bool) (f x u z : Word)
    (hc:c x u=true) (hr:reply c (rawCheck f) x u z) :
    (z++[true]).length≤f.length :=
  RawParser.verifying_assignment_bound _ _ ((arbitrary_row_teacher c f x u z hc).mp hr)
#print axioms arbitrary_row_teacher
#print axioms arbitrary_row_positive
#print axioms arbitrary_reply_paid
end ATG.G2628.Native
