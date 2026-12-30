import PaddedMenu2540
namespace ATG.PA2548
open ATG.PaperII
open ATG.PA2540

def menuWords3 (run : Nat→Nat→Word→Word) (f : CNF)
    (E D T : Nat) : List Word :=
  (List.range (T+1)).flatMap (fun t =>
    (List.range (E+1)).flatMap (fun e =>
      (List.range D).map (fun j => run e (j+1) (encodeCNF (copies f t)))))

def menu3 (run : Nat→Nat→Word→Word) (f : CNF) (E D T : Nat) : Bool :=
  (menuWords3 run f E D T).any (RawParser.verify (encodeCNF f))

theorem menu3_member (run : Nat→Nat→Word→Word) (f : CNF)
    (E D T : Nat) (w : Word) :
    w∈menuWords3 run f E D T ↔
    ∃ t≤T, ∃ e≤E, ∃ d, 1≤d ∧ d≤D ∧
      w=run e d (encodeCNF (copies f t)) := by
  constructor
  · intro h
    obtain ⟨t,ht,hm⟩ := List.mem_flatMap.mp h
    obtain ⟨e,he,hj⟩ := List.mem_flatMap.mp hm
    obtain ⟨j,hj,hw⟩ := List.mem_map.mp hj
    have ht' := List.mem_range.mp ht
    have he' := List.mem_range.mp he
    have hj' := List.mem_range.mp hj
    exact ⟨t,by omega,e,by omega,j+1,by omega,by omega,hw.symm⟩
  · rintro ⟨t,ht,e,he,d,hd,ha,hw⟩
    apply List.mem_flatMap.mpr
    refine ⟨t,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨e,List.mem_range.mpr (by omega),?_⟩
    apply List.mem_map.mpr
    refine ⟨d-1,List.mem_range.mpr (by omega),?_⟩
    have h : d-1+1=d := by omega
    rw [h,hw]

theorem menu3_exact (run : Nat→Nat→Word→Word)
    (f : CNF) (E D T : Nat) :
    menu3 run f E D T=true ↔
    ∃ t≤T, ∃ e≤E, ∃ d, 1≤d ∧ d≤D ∧
      RawParser.verify (encodeCNF (copies f t))
        (run e d (encodeCNF (copies f t)))=true := by
  unfold menu3
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,hw,hgood⟩
    obtain ⟨t,ht,e,he,d,hd,ha,hr⟩ := (menu3_member run f E D T w).mp hw
    subst w
    exact ⟨t,ht,e,he,d,hd,ha,(copies_verify f t _).mpr hgood⟩
  · rintro ⟨t,ht,e,he,d,hd,ha,hgood⟩
    let w := run e d (encodeCNF (copies f t))
    exact ⟨w,(menu3_member run f E D T w).mpr ⟨t,ht,e,he,d,hd,ha,rfl⟩,
      (copies_verify f t w).mp hgood⟩

theorem menu3_sound (run : Nat→Nat→Word→Word)
    (f : CNF) (E D T : Nat) (h : menu3 run f E D T=true) :
    ∃ w, markedVerifierGraph (encodeCNF f) w := by
  unfold menu3 at h
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h
  exact ⟨w,(RawParser.verify_iff _ _).mp hw⟩

theorem menu3_mono (run : Nat→Nat→Word→Word) (f : CNF)
    {E D T E' D' T' : Nat}
    (he : E≤E') (hd : D≤D') (ht : T≤T')
    (h : menu3 run f E D T=true) : menu3 run f E' D' T'=true := by
  obtain ⟨t,ht0,e,he0,d,hd0,hd1,hv⟩ := (menu3_exact run f E D T).mp h
  exact (menu3_exact run f E' D' T').mpr
    ⟨t,Nat.le_trans ht0 ht,e,Nat.le_trans he0 he,d,hd0,Nat.le_trans hd1 hd,hv⟩

def logMenu (run : Nat→Nat→Word→Word) (f : CNF) (a : Nat) : Bool :=
  menu3 run f (((encodeCNF f).length+2)^a) a (((encodeCNF f).length+2)^a)

def canonicalMenu (run : Nat→Nat→Word→Word) (f : CNF) (d : Nat) : Bool :=
  menu3 run f ((encodeCNF f).length+2) d (((encodeCNF f).length+2)^d)

theorem logMenu_mono (run : Nat→Nat→Word→Word) (f : CNF) {a b : Nat}
    (hab : a≤b) (h : logMenu run f a=true) : logMenu run f b=true := by
  apply menu3_mono run f (Nat.pow_le_pow_right (by omega) hab) hab
    (Nat.pow_le_pow_right (by omega) hab)
  exact h

theorem canonicalMenu_mono (run : Nat→Nat→Word→Word) (f : CNF) {a b : Nat}
    (hab : a≤b) (h : canonicalMenu run f a=true) :
    canonicalMenu run f b=true := by
  apply menu3_mono run f (Nat.le_refl _) hab (Nat.pow_le_pow_right (by omega) hab)
  exact h

theorem canonical_admits_single (run : Nat→Nat→Word→Word) (f : CNF)
    {e d D : Nat} (he : e≤(encodeCNF f).length+2)
    (hd : 1≤d) (hD : d≤D)
    (hv : RawParser.verify (encodeCNF f) (run e d (encodeCNF f))=true) :
    canonicalMenu run f D=true := by
  unfold canonicalMenu
  apply (menu3_exact _ _ _ _ _).mpr
  exact ⟨0,by omega,e,he,d,hd,hD,hv⟩

#print axioms menu3_member
#print axioms menu3_exact
#print axioms menu3_sound
#print axioms menu3_mono
#print axioms logMenu_mono
#print axioms canonicalMenu_mono
#print axioms canonical_admits_single
end ATG.PA2548
