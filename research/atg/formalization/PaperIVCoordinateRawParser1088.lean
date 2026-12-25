import PaperIVCoordinateParsedVerify1088

/-! Actual unary-header and fixed-width word scanning on the C1087 raw
serialization. Counts are represented by unary control tapes: one token
is emitted per true input bit, one consumed per recursive decrement.
The word parser never decodes words as naturals during execution.
Costs include explicit scan and width-counter return allowance. -/
namespace ATG.PaperIVCoordinate1088
open ATG.BinaryPVCut ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1087
set_option linter.unusedSectionVars false

def unaryPass : List Bool → Option (Nat × List Bool) × Nat
  | [] => (none,1)
  | false::xs => (some (0,xs),1)
  | true::xs =>
    let r := unaryPass xs
    (r.1.map fun z => (z.1+1,z.2),r.2+1)

theorem unaryPass_exact (xs : List Bool) :
    (unaryPass xs).1=readUnary xs ∧ (unaryPass xs).2≤xs.length+1 := by
  induction xs with
  | nil => simp [unaryPass,readUnary]
  | cons b xs ih =>
    cases b <;> simp [unaryPass,readUnary,ih.1] <;> omega

def takePass : Nat → List Bool → Option (List Bool × List Bool) × Nat
  | 0,xs => (some ([],xs),1)
  | _+1,[] => (none,1)
  | k+1,b::xs =>
    let z := takePass k xs
    (z.1.map fun p => (b::p.1,p.2),z.2+1)

theorem takePass_exact (k : Nat) (xs : List Bool) :
    (takePass k xs).1=(if k≤xs.length then some (xs.take k,xs.drop k) else none) ∧
    (takePass k xs).2≤k+1 := by
  induction k generalizing xs with
  | zero => simp [takePass]
  | succ k ih =>
    cases xs with
    | nil => simp [takePass]
    | cons b xs =>
      obtain ⟨he,ht⟩ := ih xs
      constructor
      · by_cases hk : k≤xs.length
        · simp [takePass,he,hk]
        · simp [takePass,he,hk]
      · simp [takePass]; omega

def rawWords (k : Nat) : Nat → List Bool → Option (List (List Bool)) × Nat
  | 0,xs => (if xs.isEmpty then some [] else none,1)
  | s+1,xs =>
    let h := takePass k xs
    match h.1 with
    | none => (none,2*h.2+1)
    | some (w,rest) =>
      let r := rawWords k s rest
      (r.1.map (w::·),r.2+2*h.2+1)

theorem rawWords_exact (k s : Nat) (xs : List Bool) :
    ((rawWords k s xs).1.map (List.map decodeBits))=readWords k s xs ∧
    (rawWords k s xs).2≤(2*(k+1)+1)*s+1 := by
  induction s generalizing xs with
  | zero =>
    simp [rawWords,readWords]
  | succ s ih =>
    obtain ⟨he,ht⟩ := takePass_exact k xs
    by_cases hk : k≤xs.length
    · obtain ⟨he',ht'⟩ := ih (xs.drop k)
      constructor
      · simp [rawWords,readWords,he,hk,←he',Option.map_map,Function.comp_def]
      · simp only [rawWords,he,if_pos hk]
        change (rawWords k s (xs.drop k)).2+2*(takePass k xs).2+1 ≤ (2*(k+1)+1)*(s+1)+1
        rw [Nat.mul_succ]
        omega
    · constructor
      · simp [rawWords,readWords,he,hk]
      · simp only [rawWords,he,if_neg hk]
        change 2*(takePass k xs).2+1≤(2*(k+1)+1)*(s+1)+1
        rw [Nat.mul_succ]
        omega

structure RawQuery where
  depth : Nat
  target : List Bool
  weights : List (List Bool)

def RawQuery.query (r : RawQuery) : Query :=
  ⟨r.depth,decodeBits r.target,r.weights.map decodeBits⟩

def rawDecode (xs : List Bool) : Option RawQuery × Nat :=
  let a := unaryPass xs
  match a.1 with
  | none => (none,a.2+1)
  | some (N,x) =>
    let b := unaryPass x
    match b.1 with
    | none => (none,a.2+b.2+1)
    | some (k,y) =>
      let c := unaryPass y
      match c.1 with
      | none => (none,a.2+b.2+c.2+1)
      | some (s,z) =>
        let d := rawWords k (s+1) z
        (match d.1 with
        | some (w::ws) => some ⟨N,w,ws⟩
        | _ => none,a.2+b.2+c.2+d.2+4)

theorem rawDecode_exact (xs : List Bool) :
    (rawDecode xs).1.map RawQuery.query=decode xs := by
  cases ha : (unaryPass xs).1 with
  | none =>
    have ha' : readUnary xs=none := (unaryPass_exact xs).1.symm.trans ha
    simp [rawDecode,decode,ha,ha']
  | some a =>
    rcases a with ⟨N,x⟩
    have ha' : readUnary xs=some (N,x) := (unaryPass_exact xs).1.symm.trans ha
    cases hb : (unaryPass x).1 with
    | none =>
      have hb' : readUnary x=none := (unaryPass_exact x).1.symm.trans hb
      simp [rawDecode,decode,ha,ha',hb,hb']
    | some b =>
      rcases b with ⟨k,y⟩
      have hb' : readUnary x=some (k,y) := (unaryPass_exact x).1.symm.trans hb
      cases hc : (unaryPass y).1 with
      | none =>
        have hc' : readUnary y=none := (unaryPass_exact y).1.symm.trans hc
        simp [rawDecode,decode,ha,ha',hb,hb',hc,hc']
      | some c =>
        rcases c with ⟨s,z⟩
        have hc' : readUnary y=some (s,z) := (unaryPass_exact y).1.symm.trans hc
        have hx := (rawWords_exact k (s+1) z).1
        cases hd : (rawWords k (s+1) z).1 with
        | none =>
          rw [hd] at hx
          simp [rawDecode,decode,ha,ha',hb,hb',hc,hc',hd,←hx]
        | some w =>
          rw [hd] at hx
          cases w <;> simp [rawDecode,decode,ha,ha',hb,hb',hc,hc',hd,←hx,RawQuery.query]

theorem unaryPass_bounds {xs : List Bool} {n : Nat} {r : List Bool}
    (h : (unaryPass xs).1=some (n,r)) :
    n≤xs.length ∧ r.length≤xs.length := by
  rw [(unaryPass_exact xs).1] at h
  have hh := readUnary_sound xs n r h
  have hl := congrArg List.length hh
  simp only [List.length_append,unary_length] at hl
  omega

theorem rawDecode_budget (xs : List Bool) :
    (rawDecode xs).2≤16*(xs.length+1)^2 := by
  unfold rawDecode
  dsimp only
  have haT := (unaryPass_exact xs).2
  cases ha : (unaryPass xs).1 with
  | none => simp [ha]; nlinarith
  | some a =>
    rcases a with ⟨N,x⟩
    obtain ⟨hN,hx⟩ := unaryPass_bounds ha
    have hbT := (unaryPass_exact x).2
    simp only [ha]
    cases hb : (unaryPass x).1 with
    | none=>simp [ha,hb]; nlinarith
    | some b =>
      rcases b with ⟨k,y⟩
      obtain ⟨hk,hy⟩ := unaryPass_bounds hb
      have hcT := (unaryPass_exact y).2
      simp only [hb]
      cases hc : (unaryPass y).1 with
      | none=>simp [ha,hb,hc]; nlinarith
      | some c =>
        rcases c with ⟨s,z⟩
        obtain ⟨hs,hz⟩ := unaryPass_bounds hc
        have hdT := (rawWords_exact k (s+1) z).2
        have hbound : (2*(k+1)+1)*(s+1)≤(2*(xs.length+1)+1)*(xs.length+1) :=
          Nat.mul_le_mul (by omega) (by omega)
        simp only [hc]
        have ht : (rawWords k (s+1) z).2≤(2*(xs.length+1)+1)*(xs.length+1)+1 := by omega
        nlinarith

theorem rawWords_width (k s : Nat) (xs : List Bool) (ws : List (List Bool))
    (h : (rawWords k s xs).1=some ws) :
    ws.length=s ∧ ∀ w∈ws,w.length=k := by
  induction s generalizing xs ws with
  | zero =>
    simp only [rawWords] at h
    split at h
    · simp at h
      subst ws
      simp
    · contradiction
  | succ s ih =>
    have he := (takePass_exact k xs).1
    by_cases hk : k≤xs.length
    · simp only [rawWords,he,if_pos hk,Option.map_eq_some_iff] at h
      obtain ⟨vs,hv,rfl⟩ := h
      obtain ⟨hl,hW⟩ := ih _ _ hv
      refine ⟨by simp [hl],?_⟩
      intro w hw
      rcases List.mem_cons.mp hw with rfl|hw
      · simp [Nat.min_eq_left hk]
      · exact hW _ hw
    · simp [rawWords,he,hk] at h

theorem rawDecode_width (xs : List Bool) (r : RawQuery)
    (h : (rawDecode xs).1=some r) :
    r.target.length≤xs.length ∧ ∀ w∈r.weights,w.length≤xs.length := by
  unfold rawDecode at h
  dsimp only at h
  cases ha : (unaryPass xs).1 with
  | none=>simp [ha] at h
  | some a =>
    rcases a with ⟨N,x⟩
    obtain ⟨_,hx⟩ := unaryPass_bounds ha
    simp only [ha] at h
    cases hb : (unaryPass x).1 with
    | none=>simp [hb] at h
    | some b =>
      rcases b with ⟨k,y⟩
      obtain ⟨hk,hy⟩ := unaryPass_bounds hb
      simp only [hb] at h
      cases hc : (unaryPass y).1 with
      | none=>simp [hc] at h
      | some c =>
        rcases c with ⟨s,z⟩
        simp only [hc] at h
        cases hd : (rawWords k (s+1) z).1 with
        | none=>simp [hd] at h
        | some w =>
          cases w with
          | nil=>simp [hd] at h
          | cons w ws =>
            simp [hd] at h
            subst r
            obtain ⟨_,hh⟩ := rawWords_width k (s+1) z (w::ws) hd
            refine ⟨?_,?_⟩
            · exact (hh w (by simp)).le.trans (hk.trans hx)
            · intro a ha
              exact (hh a (by simp [ha])).le.trans (hk.trans hx)

#print axioms unaryPass_exact
#print axioms takePass_exact
#print axioms rawWords_exact
#print axioms rawDecode_exact
#print axioms unaryPass_bounds
#print axioms rawDecode_budget
#print axioms rawWords_width
#print axioms rawDecode_width
end ATG.PaperIVCoordinate1088
