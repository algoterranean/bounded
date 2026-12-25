import PaperIVBalancedSize1077

/-! The canonical sparsifier is parsimonious on F₂-rational projective
points, not just an existence reduction. The coordinate-only matrix
presentation also has a unique lifted point above each source point. -/
namespace ATG.PaperIVBalanced1077

def recoverSource {α : Type*} {m : Nat} (W : Variable α m→Variable α m→Bool) : α→Bool :=
  project (diagonal W)

theorem canonical_coordinate_unique_extension {n m : Nat} (zero : Fin n)
    (R : System (Fin n) m) (x : Fin n→Bool) :
    SourcePoint R x ↔
      ∃! W : Variable (Fin n) m→Variable (Fin n) m→Bool,
        CoordinatePoint (canonicalRows zero R) W ∧ recoverSource W=x := by
  constructor
  · intro hx
    let z:=pull zero R x
    have hz := pull_point zero R (rootList n) (occurrenceList m) x hx
    have hlit := (literal_split_iff zero R (List.finRange m) (rootList n)
      (occurrenceList m) (fun r=>List.mem_finRange r) z).mpr hz
    have hW : CoordinatePoint (canonicalRows zero R) (outer z):=outer_coordinate _ _ hlit
    refine ⟨outer z,⟨hW,?_⟩,?_⟩
    · simp [recoverSource,diagonal_outer,z,project_pull]
    · intro W h
      obtain ⟨he,hpt⟩:=coordinate_factor _ W h.1
      have hs := (literal_split_iff zero R (List.finRange m) (rootList n)
        (occurrenceList m) (fun r=>List.mem_finRange r) (diagonal W)).mp hpt
      have hc := coherence zero R (rootList n) (occurrenceList m)
        (rootList_covers n) (occurrenceList_covers m) (diagonal W) hs.2.1
      have hxproj : project (diagonal W)=x:=h.2
      calc
        W=outer (diagonal W):=he
        _=outer (pull zero R (project (diagonal W))):=congrArg outer hc
        _=outer z:=by rw [hxproj]
  · rintro ⟨W,⟨hW,hr⟩,_⟩
    obtain ⟨he,hp⟩:=coordinate_factor _ W hW
    have hs := (literal_split_iff zero R (List.finRange m) (rootList n)
      (occurrenceList m) (fun r=>List.mem_finRange r) (diagonal W)).mp hp
    change project (diagonal W)=x at hr
    rw [←hr]
    exact project_point zero R (rootList n) (occurrenceList m)
      (rootList_covers n) (occurrenceList_covers m) (diagonal W) hs

#print axioms canonical_coordinate_unique_extension
end ATG.PaperIVBalanced1077
