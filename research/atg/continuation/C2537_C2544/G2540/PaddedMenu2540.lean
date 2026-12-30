import PaperII
namespace ATG.PA2540
open ATG.PaperII
open ATG.PaperII.Selector

/-- Actual marked raw padding by repeating the original clause list.
The marker appears once, after all copies; no new variable or witness. -/
def copies (f : CNF) : Nat→CNF
  | 0 => f
  | t+1 => f ++ copies f t

theorem copies_mem (f : CNF) (t : Nat) (c : List Literal) :
    c∈copies f t ↔ c∈f := by
  induction t with
  | zero => rfl
  | succ t ih => simp [copies,ih]

theorem copies_width (f : CNF) (t : Nat) :
    formulaWidth (copies f t)=formulaWidth f := by
  apply Nat.le_antisymm
  · apply width_le
    intro c hc l hl
    have h := literal_lt_width ((copies_mem f t c).mp hc) hl
    omega
  · apply width_le
    intro c hc l hl
    have h := literal_lt_width ((copies_mem f t c).mpr hc) hl
    omega

theorem copies_semantic (f : CNF) (t : Nat) (a : Word) :
    semanticVerify (copies f t) a=true ↔ semanticVerify f a=true := by
  rw [semantic_iff,semantic_iff,copies_width]
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun c hc => h c ((copies_mem f t c).mpr hc)⟩
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun c hc => h c ((copies_mem f t c).mp hc)⟩

theorem copies_verify (f : CNF) (t : Nat) (a : Word) :
    RawParser.verify (encodeCNF (copies f t)) a=true ↔
    RawParser.verify (encodeCNF f) a=true := by
  unfold RawParser.verify
  rw [RawParser.parse_complete,RawParser.parse_complete]
  cases h : RawParser.stripMarker a with
  | none => simp
  | some bits => exact copies_semantic f t bits

def rawBody (f : CNF) : Word := (f.map encodeClause).flatten

theorem body_append (f g : CNF) : rawBody (f++g)=rawBody f++rawBody g := by
  simp [rawBody,List.map_append]

theorem copies_body_length (f : CNF) (t : Nat) :
    (rawBody (copies f t)).length=(t+1)*(rawBody f).length := by
  induction t with
  | zero => simp [copies]
  | succ t ih =>
    rw [copies,body_append,List.length_append,ih,Nat.add_mul (t+1) 1,Nat.one_mul]
    omega

theorem copies_raw_length (f : CNF) (t : Nat) :
    (encodeCNF (copies f t)).length=(t+1)*(encodeCNF f).length-t := by
  have h := copies_body_length f t
  change (rawBody (copies f t)++[true]).length =
    (t+1)*(rawBody f++[true]).length-t
  simp only [List.length_append,List.length_cons,List.length_nil,Nat.zero_add] at *
  rw [h,Nat.mul_add,Nat.mul_one]
  omega

theorem copies_raw_bound (f : CNF) (t : Nat) :
    (encodeCNF (copies f t)).length≤(t+1)*(encodeCNF f).length := by
  rw [copies_raw_length]
  exact Nat.sub_le _ _

/-- The only search interface is actual output bytes from a paid run.
Each candidate may be completely erroneous; acceptance always checks
the original raw verifier. No common successful candidate assumed. -/
def menuWords (run : Nat→Nat→Word→Word)
    (f : CNF) (a T : Nat) : List Word :=
  (List.range (T+1)).flatMap (fun t =>
    (List.range (a+1)).flatMap (fun e =>
      (List.range a).map (fun j => run e (j+1) (encodeCNF (copies f t)))))

def menuAccept (run : Nat→Nat→Word→Word)
    (f : CNF) (a T : Nat) : Bool :=
  (menuWords run f a T).any (RawParser.verify (encodeCNF f))

theorem menu_member (run : Nat→Nat→Word→Word)
    (f : CNF) (a T : Nat) (w : Word) :
    w∈menuWords run f a T ↔
    ∃ t≤T, ∃ e≤a, ∃ d, 1≤d ∧ d≤a ∧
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

theorem menu_exact (run : Nat→Nat→Word→Word)
    (f : CNF) (a T : Nat) :
    menuAccept run f a T=true ↔
    ∃ t≤T, ∃ e≤a, ∃ d, 1≤d ∧ d≤a ∧
      RawParser.verify (encodeCNF (copies f t))
        (run e d (encodeCNF (copies f t)))=true := by
  unfold menuAccept
  rw [List.any_eq_true]
  constructor
  · rintro ⟨w,hw,hgood⟩
    obtain ⟨t,ht,e,he,d,hd,ha,hr⟩ := (menu_member run f a T w).mp hw
    subst w
    exact ⟨t,ht,e,he,d,hd,ha,(copies_verify f t _).mpr hgood⟩
  · rintro ⟨t,ht,e,he,d,hd,ha,hgood⟩
    let w := run e d (encodeCNF (copies f t))
    exact ⟨w,(menu_member run f a T w).mpr ⟨t,ht,e,he,d,hd,ha,rfl⟩,
      (copies_verify f t w).mp hgood⟩

theorem menu_sound (run : Nat→Nat→Word→Word)
    (f : CNF) (a T : Nat) (h : menuAccept run f a T=true) :
    ∃ w, markedVerifierGraph (encodeCNF f) w := by
  unfold menuAccept at h
  obtain ⟨w,_,hw⟩ := List.any_eq_true.mp h
  exact ⟨w,(RawParser.verify_iff _ _).mp hw⟩

#print axioms copies_mem
#print axioms copies_width
#print axioms copies_semantic
#print axioms copies_verify
#print axioms body_append
#print axioms copies_body_length
#print axioms copies_raw_length
#print axioms copies_raw_bound
#print axioms menu_member
#print axioms menu_exact
#print axioms menu_sound
end ATG.PA2540
