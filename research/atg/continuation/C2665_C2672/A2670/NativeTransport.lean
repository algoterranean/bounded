import PaperII
import Layout
namespace AnchorTag2670
open ATG.PaperII

def mapLit (ps : List Nat) (l : Literal) : Literal := ⟨ps[l.zeroBasedName]?.getD 0,l.positive⟩

theorem extraction_lit (ps : List Nat) (w : Word) (l : Literal)
    (h : l.zeroBasedName < ps.length)
    (hp : ∀ i∈ps,i<w.length) : litTrue (extract ps w) l = litTrue w (mapLit ps l) := by
  have hmem : ps[l.zeroBasedName] ∈ ps := List.getElem_mem _
  have hb := hp _ hmem
  simp [litTrue,extract,mapLit,List.getElem?_eq_getElem h,List.getElem?_eq_getElem hb]

theorem remapped_anchor (A : CNF) (ps : List Nat) (w : Word)
    (hlen : ps.length = formulaWidth A) (hp : ∀ i∈ps,i<w.length)
    (h : Selector.bodyTrue (A.map (fun C=>C.map (mapLit ps))) w) :
    semanticVerify A (extract ps w)=true := by
  apply (Selector.semantic_iff _ _).mpr
  refine ⟨by simpa [extract] using hlen,?_⟩
  intro c hc
  have hh : c.map (mapLit ps) ∈ A.map (fun C=>C.map (mapLit ps)) := List.mem_map.mpr ⟨c,hc,rfl⟩
  obtain ⟨l,hl,hv⟩ := h _ hh
  obtain ⟨orig,ho,he⟩ := List.mem_map.mp hl
  refine ⟨orig,ho,?_⟩
  rw [extraction_lit ps w orig (by rw [hlen]; exact Selector.literal_lt_width hc ho) hp,he]
  exact hv

/-- Every genuine selector-family assignment has an actual satisfying
component assignment which is a literal prefix, not just a witness found
using knowledge of the arbitrary source or receipt. -/
theorem family_prefix_project (fs : List CNF) (w : Word)
    (h : semanticVerify (Selector.family fs) w=true) :
    ∃ f∈fs, ∃ a z : Word, w=a++z ∧ semanticVerify f a=true := by
  induction fs generalizing w with
  | nil => simp [Selector.family,emptyClause_semantic_reject] at h
  | cons f fs ih =>
    rcases Selector.disj_extract f (Selector.family fs) w h with hl|hr
    · exact ⟨f,by simp, w.take (formulaWidth f),w.drop (formulaWidth f),
        (List.take_append_drop _ _).symm,hl⟩
    · obtain ⟨g,hg,a,z,haz,hv⟩ := ih _ hr
      refine ⟨g,by simp [hg],a,z++w.drop (formulaWidth (Selector.family fs)),?_ ,hv⟩
      rw [←List.append_assoc,←haz,List.take_append_drop]

/-- A tagged source carries all metadata inside the witness. The semantic
conditions are precisely what the literal-subset or actual ER implication
certificate is required to establish. -/
def Tagged (A F : CNF) : Prop := ∃ t body, body.length=formulaWidth A*t ∧
    ∀ w, semanticVerify F w=true →
      (∃ rest, w=header t body++rest) ∧
      (∀ i∈readPositions (formulaWidth A) (header t body),i<w.length) ∧
      Selector.bodyTrue (A.map (fun C=>C.map (mapLit (readPositions (formulaWidth A) (header t body))))) w

theorem tagged_decode (A F : CNF) (h : Tagged A F) (w extra : Word)
    (hw : semanticVerify F w=true) : semanticVerify A (decoder (formulaWidth A) (w++extra))=true := by
  obtain ⟨t,body,hbody,h⟩ := h
  obtain ⟨⟨rest,hr⟩,hp,hm⟩ := h w hw
  rw [hr] at hp ⊢
  rw [decoder_prefix_stable _ _ _ _ _ hbody hp, decoded_layout _ _ _ _ hbody]
  rw [←hr]
  exact remapped_anchor A _ w (readPositions_length _ _) (by simpa [hr] using hp) hm

theorem mixed_family_decode (A : CNF) (fs : List CNF)
    (h : ∀ f∈fs, Tagged A f ∨ ∀ w, semanticVerify f w=false)
    (w : Word) (hw : semanticVerify (Selector.family fs) w=true) :
    semanticVerify A (decoder (formulaWidth A) w)=true := by
  obtain ⟨f,hf,a,z,haz,hv⟩ := family_prefix_project fs w hw
  rcases h f hf with ht|hn
  · rw [haz];exact tagged_decode A f ht a z hv
  · rw [hn a] at hv;contradiction

def units (h : Word) : CNF := (List.range h.length).map fun i=>[⟨i,h[i]?.getD false⟩]

def required (A : CNF) (t : Nat) (body : Word) : CNF :=
  let h := header t body
  units h ++ A.map (fun C=>C.map (mapLit (readPositions (formulaWidth A) h)))

theorem forced_header (h w : Word) (hlen : h.length≤w.length)
    (hu : Selector.bodyTrue (units h) w) : ∃ rest, w=h++rest := by
  have ht : w.take h.length = h := by
    apply List.ext_getElem
    · simp [List.length_take,Nat.min_eq_left hlen]
    · intro i hi₁ hi₂
      have hc : [⟨i,h[i]?.getD false⟩] ∈ units h := by
        exact List.mem_map.mpr ⟨i,List.mem_range.mpr hi₂,rfl⟩
      obtain ⟨l,hl,hv⟩ := hu _ hc
      have he : l=⟨i,h[i]?.getD false⟩ := by simpa using hl
      subst l
      have hiw : i<w.length := Nat.lt_of_lt_of_le hi₂ hlen
      simp [litTrue,List.getElem?_eq_getElem hi₂,List.getElem?_eq_getElem hiw] at hv
      simpa using hv
  refine ⟨w.drop h.length,?_⟩
  calc
    w = w.take h.length ++ w.drop h.length := (List.take_append_drop _ _).symm
    _ = h ++ w.drop h.length := by simp only [ht]

theorem required_entailment_tagged (A F : CNF) (t : Nat) (body : Word)
    (hb : body.length=formulaWidth A*t)
    (hh : (header t body).length≤formulaWidth F)
    (hp : ∀ i∈readPositions (formulaWidth A) (header t body),i<formulaWidth F)
    (h : ∀ w, semanticVerify F w=true → Selector.bodyTrue (required A t body) w) : Tagged A F := by
  refine ⟨t,body,hb,fun w hw=>?_⟩
  have hwlen := ((Selector.semantic_iff _ _).mp hw).1
  have hu := h w hw
  refine ⟨forced_header _ _ (by omega) (fun c hc=>hu c (List.mem_append_left _ hc)),?_,?_⟩
  · intro i hi;rw [hwlen];exact hp i hi
  · intro c hc;exact hu c (List.mem_append_right _ hc)

#print axioms forced_header
#print axioms required_entailment_tagged
#print axioms extraction_lit
#print axioms remapped_anchor
#print axioms family_prefix_project
#print axioms tagged_decode
#print axioms mixed_family_decode
end AnchorTag2670
