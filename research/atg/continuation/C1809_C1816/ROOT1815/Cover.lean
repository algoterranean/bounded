import Std
namespace Root1815

-- Literal witness transports and cache interfaces are explicit hypotheses.
theorem negative_cover_sound {F W S I G U Cert : Type}
    (f : F) (val : F → W → Prop) (coreVal : G → U → Prop)
    (row : F → W → S) (chosen : S → I) (key : F → S → I → G)
    (sig : G → Cert → Prop) (cert : S → Cert)
    (pick : ∀ f w i, val f w → ∃ u, coreVal (key f (row f w) i) u)
    (covered : ∀ s, sig (key f s (chosen s)) (cert s))
    (w : W) (hw : val f w) :
    ∃ g u z, coreVal g u ∧ sig g z := by
  obtain ⟨u,hu⟩ := pick f w (chosen (row f w)) hw
  exact ⟨key f (row f w) (chosen (row f w)), u, cert (row f w),
    hu, covered (row f w)⟩

theorem row_positive {F W S I G U : Type}
    (f : F) (s : S) (key : F → S → I → G)
    (val : F → W → Prop) (coreVal : G → U → Prop)
    (glue : ∀ z : I → U, (∀ i, coreVal (key f s i) (z i)) → ∃ w, val f w)
    (z : I → U) (hz : ∀ i, coreVal (key f s i) (z i)) :
    ∃ w, val f w := glue z hz

-- A finite source catalogue gives a literal count of possible local
-- row keys, independent of multiplicity and global combinations.
theorem local_catalogue_count {T G S : Type}
    (templates : List T) (rows : List S) (mk : T → S → G) :
    (templates.flatMap (fun t => rows.map (mk t))).length =
      templates.length * rows.length := by
  induction templates with
  | nil => simp
  | cons t ts ih =>
    simp [List.flatMap_cons,ih,Nat.succ_mul,Nat.add_comm]

theorem local_catalogue_member {T G S : Type}
    (templates : List T) (rows : List S) (mk : T → S → G)
    (t : T) (s : S) (ht : t ∈ templates) (hs : s ∈ rows) :
    mk t s ∈ templates.flatMap (fun t => rows.map (mk t)) := by
  apply List.mem_flatMap.mpr
  exact ⟨t,ht,List.mem_map.mpr ⟨s,hs,rfl⟩⟩

#print axioms negative_cover_sound
#print axioms row_positive
#print axioms local_catalogue_count
#print axioms local_catalogue_member
end Root1815
