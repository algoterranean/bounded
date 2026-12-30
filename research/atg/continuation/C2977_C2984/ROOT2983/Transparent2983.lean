import PaperII
namespace Transparent2983
open ATG.PaperII

def complement (l : Literal) : Literal := ⟨l.zeroBasedName, !l.positive⟩
def pos (j : Nat) : Literal := ⟨j,true⟩

def orRows (u v : Literal) (z : Nat) : CNF :=
  [[complement u, pos z], [complement v, pos z], [u,v,complement (pos z)]]

def valClauses (w : Word) (F : CNF) : Bool :=
  F.all fun c => c.any (litTrue w)

theorem orRows_width (u v : Literal) (z : Nat) :
    ∀ c ∈ orRows u v z, c.length ≤ 3 := by
  simp [orRows]

theorem orRows_exact (w : Word) (u v : Literal) (z : Nat)
    (hu : u.zeroBasedName < w.length) (hv : v.zeroBasedName < w.length)
    (hz : z < w.length) :
    valClauses w (orRows u v z) = true ↔
      litTrue w (pos z) = (litTrue w u || litTrue w v) := by
  rcases u with ⟨i,p⟩
  rcases v with ⟨j,q⟩
  have hi := List.getElem?_eq_getElem hu
  have hj := List.getElem?_eq_getElem hv
  have hk := List.getElem?_eq_getElem hz
  simp only [valClauses, orRows, List.all_cons, List.all_nil, List.any_cons,
    List.any_nil, Bool.or_false, Bool.and_true, complement, pos, litTrue, hi,hj,hk]
  cases p <;> cases q <;> cases w[i] <;> cases w[j] <;> cases w[z] <;> decide

/-- Actual clause list, using one fresh OR output per additional literal. -/
def chainRows (u : Literal) (rest : List Literal) (next : Nat) : CNF :=
  match rest with
  | [] => [[u]]
  | v::rs => orRows u v next ++ chainRows (pos next) rs (next+1)

theorem chainRows_width (u : Literal) (rest : List Literal) (next : Nat) :
    ∀ c ∈ chainRows u rest next, c.length ≤ 3 := by
  induction rest generalizing u next with
  | nil => simp [chainRows]
  | cons v rs ih =>
    intro c hc
    simp only [chainRows, List.mem_append] at hc
    rcases hc with h|h
    · exact orRows_width u v next c h
    · exact ih _ _ c h

theorem chainRows_sound (w : Word) (u : Literal) (rest : List Literal)
    (next : Nat) (hu : u.zeroBasedName < w.length)
    (hr : ∀ v ∈ rest, v.zeroBasedName < w.length)
    (ha : next + rest.length ≤ w.length) :
    valClauses w (chainRows u rest next) = true →
      (litTrue w u || rest.any (litTrue w)) = true := by
  induction rest generalizing u next with
  | nil => simp [chainRows,valClauses]
  | cons v rs ih =>
    intro h
    have hn : next < w.length := by simp only [List.length_cons] at ha; omega
    have hvr : v.zeroBasedName < w.length := hr _ (by simp)
    have ha' : next+1+rs.length ≤ w.length := by simp only [List.length_cons] at ha; omega
    have hr' : ∀ t ∈ rs, t.zeroBasedName < w.length := fun t ht => hr t (by simp [ht])
    simp only [chainRows,valClauses,List.all_append,Bool.and_eq_true] at h
    have he := (orRows_exact w u v next hu hvr hn).mp h.1
    have hc := ih (pos next) (next+1) (by exact hn) hr' ha' h.2
    simp only [List.any_cons, ← Bool.or_assoc]
    rwa [←he]


theorem lit_append_old (w tail : Word) (l : Literal)
    (h : l.zeroBasedName < w.length) :
    litTrue (w ++ tail) l = litTrue w l := by
  unfold litTrue
  rw [List.getElem?_append_left h]

theorem any_append_old (w tail : Word) (ls : List Literal)
    (h : ∀ l ∈ ls, l.zeroBasedName < w.length) :
    ls.any (litTrue (w ++ tail)) = ls.any (litTrue w) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    simp only [List.any_cons]
    rw [lit_append_old w tail l (h l (by simp))]
    rw [ih (fun t ht => h t (by simp [ht]))]

def liftChain (w : Word) (u : Literal) (rest : List Literal) : Word :=
  match rest with
  | [] => w
  | v::rs =>
      liftChain (w ++ [litTrue w u || litTrue w v]) (pos w.length) rs

theorem liftChain_extends (w : Word) (u : Literal) (rest : List Literal) :
    ∃ tail, liftChain w u rest = w ++ tail := by
  induction rest generalizing w u with
  | nil => exact ⟨[],by simp [liftChain]⟩
  | cons v rs ih =>
    obtain ⟨tail,ht⟩ := ih (w ++ [litTrue w u || litTrue w v]) (pos w.length)
    exact ⟨(litTrue w u || litTrue w v)::tail, by
      simp [liftChain,ht,List.append_assoc]⟩

theorem liftChain_count (w : Word) (u : Literal) (rest : List Literal) :
    (liftChain w u rest).length = w.length + rest.length := by
  induction rest generalizing w u with
  | nil => simp [liftChain]
  | cons v rs ih =>
    simp only [liftChain,ih,List.length_append,List.length_cons,List.length_nil]
    omega

theorem liftChain_exact (w : Word) (u : Literal) (rest : List Literal)
    (hu : u.zeroBasedName < w.length)
    (hr : ∀ v ∈ rest, v.zeroBasedName < w.length) :
    valClauses (liftChain w u rest) (chainRows u rest w.length) =
      (litTrue w u || rest.any (litTrue w)) := by
  induction rest generalizing w u with
  | nil => simp [liftChain,chainRows,valClauses]
  | cons v rs ih =>
    let b := litTrue w u || litTrue w v
    let w' := w ++ [b]
    have hl : w'.length = w.length + 1 := by simp [w']
    have hv : v.zeroBasedName < w.length := hr _ (by simp)
    have hup : u.zeroBasedName < w'.length := by omega
    have hvp : v.zeroBasedName < w'.length := by omega
    have hzp : (pos w.length).zeroBasedName < w'.length := by simp [pos,hl]
    have hpv : litTrue w' (pos w.length) = b := by
      simp [pos,litTrue,w']
    obtain ⟨tail,hext⟩ := liftChain_extends w' (pos w.length) rs
    have hfu : u.zeroBasedName < (liftChain w' (pos w.length) rs).length := by
      rw [hext,List.length_append]; omega
    have hfv : v.zeroBasedName < (liftChain w' (pos w.length) rs).length := by
      rw [hext,List.length_append]; omega
    have hfz : w.length < (liftChain w' (pos w.length) rs).length := by
      rw [hext,List.length_append]; omega
    have hgate : valClauses (liftChain w' (pos w.length) rs) (orRows u v w.length) = true := by
      apply (orRows_exact _ _ _ _ hfu hfv hfz).mpr
      rw [hext,lit_append_old w' tail (pos w.length) hzp,
          lit_append_old w' tail u hup,lit_append_old w' tail v hvp,hpv]
      rw [show litTrue w' u = litTrue w u from lit_append_old w [b] u hu,
          show litTrue w' v = litTrue w v from lit_append_old w [b] v hv]
    have hrp : ∀ t ∈ rs, t.zeroBasedName < w'.length := by
      intro t ht
      have := hr t (by simp [ht])
      omega
    have htail := ih w' (pos w.length) hzp hrp
    rw [hl] at htail
    have hany : rs.any (litTrue w') = rs.any (litTrue w) :=
      any_append_old w [b] rs (fun t ht => hr t (by simp [ht]))
    change valClauses (liftChain w' (pos w.length) rs)
      (orRows u v w.length ++ chainRows (pos w.length) rs (w.length+1)) = _
    simp only [valClauses,List.all_append]
    change (valClauses (liftChain w' (pos w.length) rs) (orRows u v w.length) &&
      valClauses (liftChain w' (pos w.length) rs) (chainRows (pos w.length) rs (w.length+1))) = _
    rw [hgate,htail,hpv,hany]
    simp [b,Bool.or_assoc]

theorem marker_verify (f : CNF) (w : Word) :
    RawParser.verify (encodeCNF f) (w ++ [true]) =
      ((w.length == formulaWidth f) && valClauses w f) := by
  unfold RawParser.verify
  rw [RawParser.parse_complete, (RawParser.stripMarker_iff _ _).mpr rfl]
  rfl

/-- Quantifier/polarity bridge independent of physical trace transport. -/
theorem signed_relation_transport {A B W V : Type}
    (RA : A → W → Prop) (RB : B → V → Prop)
    (f : A → B) (lift : A → W → V) (project : A → V → W)
    (hl : ∀ x w, RA x w → RB (f x) (lift x w))
    (hp : ∀ x v, RB (f x) v → RA x (project x v))
    (x : A) (w : W) (v : V) (yes : Bool)
    (h : if yes then RB (f x) v else ¬ RB (f x) (lift x w)) :
    if yes then RA x (project x v) else ¬ RA x w := by
  cases yes with
  | false => exact fun hw => h (hl x w hw)
  | true => exact hp x v h


/-- A decision-only equivalence suffices when all challenges have authentic records
    for a single deterministic run. No choice across a variable-length list. -/
theorem decisionOnlySigned {W V Z : Type}
    (RA : W → Prop) (RB : V → Prop)
    (Q : V → Z → Prop) (sign : Z → Bool) (dummy : V)
    (equiv : (∃ w, RA w) ↔ ∃ v, RB v)
    (total : ∀ v, ∃ z, Q v z)
    (uniqueSign : ∀ v z v' z', Q v z → Q v' z' → sign z = sign z')
    (sound : ∀ v z, Q v z → if sign z then ∃ v', RB v' else ¬ RB v) :
    ∃ z, Q dummy z ∧ (if sign z then ∃ w, RA w else ∀ w, ¬ RA w) := by
  obtain ⟨z,hz⟩ := total dummy
  refine ⟨z,hz,?_⟩
  by_cases h : sign z = true
  · simp [h]
    have hb := sound dummy z hz
    simp [h] at hb
    exact equiv.mpr hb
  · have hn : sign z = false := by cases hs : sign z <;> simp_all
    simp [hn]
    intro w hw
    obtain ⟨v,hv⟩ := equiv.mp ⟨w,hw⟩
    obtain ⟨z',hz'⟩ := total v
    have he := uniqueSign dummy z v z' hz hz'
    have hn' : sign z' = false := he.symm.trans hn
    have hs := sound v z' hz'
    simp [hn'] at hs
    exact hs hv


/-- Ordinary physical overhead can be absorbed into one transformed unary degree.
    This is a numerical upper bound, not an instruction to allocate the nominal power. -/
theorem reduction_clock (b c d e k C x y t T : Nat)
    (hb : 2 ≤ b) (hc : 1 ≤ c) (hd : 1 ≤ d)
    (hx : x ≤ b) (hy : y+2 ≤ b^c)
    (ht : t ≤ (y+2)^d)
    (hT : T ≤ C * (x+y+e+t+2)^k) :
    T ≤ b^(k*(c*d+e+4)+C) := by
  let M := c*d+e+1
  have hcd : c ≤ c*d := by simpa using Nat.mul_le_mul_left c hd
  have hM : c*d ≤ M := by dsimp [M]; omega
  have hM1 : 1 ≤ M := by dsimp [M]; omega
  have hMc : c ≤ M := Nat.le_trans hcd hM
  have hbase : b ≤ b^M := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < b) hM1
  have hty : t ≤ b^(c*d) := by
    calc
      t ≤ (y+2)^d := ht
      _ ≤ (b^c)^d := Nat.pow_le_pow_left hy d
      _ = b^(c*d) := by rw [Nat.pow_mul]
  have htyM := Nat.le_trans hty (Nat.pow_le_pow_right (by omega : 0 < b) hM)
  have hyM : y ≤ b^M := Nat.le_trans (by omega : y ≤ b^c)
    (Nat.pow_le_pow_right (by omega : 0 < b) hMc)
  have he0 : e ≤ 2^e := Nat.le_of_lt (Nat.lt_two_pow_self)
  have he1 : e ≤ b^e := Nat.le_trans he0 (Nat.pow_le_pow_left hb e)
  have heM : e ≤ b^M := Nat.le_trans he1 (Nat.pow_le_pow_right (by omega : 0 < b)
    (by dsimp [M]; omega))
  have hxM := Nat.le_trans hx hbase
  have h2M := Nat.le_trans hb hbase
  have hsum : x+y+e+t+2 ≤ 5*(b^M) := by omega
  have h5 : 5 ≤ b^3 := Nat.le_trans (by decide : 5 ≤ 2^3) (Nat.pow_le_pow_left hb 3)
  have hsum' : x+y+e+t+2 ≤ b^(M+3) := by
    rw [Nat.pow_add,Nat.mul_comm]
    exact Nat.le_trans hsum (Nat.mul_le_mul_right _ h5)
  have hc0 : C ≤ b^C := Nat.le_trans (Nat.le_of_lt (Nat.lt_two_pow_self))
    (Nat.pow_le_pow_left hb C)
  calc
    T ≤ C * (x+y+e+t+2)^k := hT
    _ ≤ b^C * (b^(M+3))^k := Nat.mul_le_mul hc0 (Nat.pow_le_pow_left hsum' k)
    _ = b^(k*(c*d+e+4)+C) := by
      rw [← Nat.pow_mul, ← Nat.pow_add, Nat.add_comm C, Nat.mul_comm (M+3)]

#print axioms reduction_clock
#print axioms decisionOnlySigned
#print axioms orRows_width
#print axioms orRows_exact
#print axioms chainRows_width
#print axioms chainRows_sound
#print axioms lit_append_old
#print axioms liftChain_extends
#print axioms liftChain_count
#print axioms liftChain_exact
#print axioms marker_verify
#print axioms signed_relation_transport
end Transparent2983
