import BoundedFormulaCircuit

/-! Exact syntactic substitution and finite case enumeration for
varying numerical inputs. Every actual case is selected by a genuine
gate, not an externally supplied advice bit. -/
namespace ATG.BoundedCircuitComposition
open ATG.TwoSorted ATG.BoundedSelectorEval ATG.BoundedFormulaCircuit

def substGate (R : Nat → Nat → Gate) : Gate → Gate
  | .const b => .const b
  | .read j i => R j i
  | .neg g => .neg (substGate R g)
  | .all k f => .all k fun i => substGate R (f i)
  | .any k f => .any k fun i => substGate R (f i)

theorem subst_correct (X : Nat → Nat → Prop) (R : Nat → Nat → Gate) (g : Gate) :
    holds X (substGate R g) ↔ holds (fun j i => holds X (R j i)) g := by
  induction g with
  | const | read => rfl
  | neg g ih => exact not_congr ih
  | all k f ih => exact forall_congr' ih
  | any k f ih => exact exists_congr ih

theorem subst_depth (R : Nat → Nat → Gate) (D : Nat)
    (hR : ∀ j i, boundedDepth D (R j i)) :
    ∀ d g, boundedDepth d g → boundedDepth (D+d) (substGate R g) := by
  intro d
  induction d with
  | zero =>
    intro g hg
    cases g with
    | const b => cases D <;> trivial
    | read j i => exact hR j i
    | all | any | neg => exact False.elim hg
  | succ d ih =>
    intro g hg
    cases g with
    | const => trivial
    | read j i => exact depth_le (by omega : D≤D+d+1) _ (hR j i)
    | neg g => exact ih g hg
    | all k f | any k f => intro i; exact ih (f i) (hg i)

theorem subst_fan (R : Nat → Nat → Gate) (B : Nat)
    (hR : ∀ j i, fanBound B (R j i)) (g : Gate) :
    fanBound B g → fanBound B (substGate R g) := by
  induction g with
  | const => intro _; trivial
  | read j i => intro _; exact hR j i
  | neg g ih => intro h; exact ⟨h.1,ih h.2⟩
  | all k f ih | any k f ih =>
    intro h
    exact ⟨h.1,fun i=>ih i (h.2 i)⟩

def truncate (k : Nat) (n : Nat → Nat) : Nat → Nat :=
  fun i => if i<k then n i else 0

theorem trunc_agree (k : Nat) (n : Nat → Nat) : Agree k (truncate k n) n := by
  intro i hi
  simp [truncate,hi]

theorem truncate_succ (k : Nat) (n : Nat → Nat) :
    truncate (k+1) n = push (n 0) (truncate k (fun j=>n (j+1))) := by
  funext j
  cases j with
  | zero => simp [truncate,push]
  | succ j => simp [truncate,push,Nat.succ_lt_succ_iff]

/-- Enumerate k coordinates in the fixed finite range 0..B.
A tag circuit is supplied for each value of each coordinate; the
payload is called on the actual enumerated tuple with zero defaults. -/
def caseMux (B : Nat) (tag : Nat → Nat → Gate) :
    (k : Nat) → ((Nat → Nat) → Gate) → Gate
  | 0, f => f (fun _ => 0)
  | k+1, f => mux (B+1) (fun i => tag 0 i.val)
      (fun i => caseMux B (fun j v => tag (j+1) v) k (fun n => f (push i.val n)))

theorem caseMux_correct (X : Nat → Nat → Prop) (B : Nat) :
    ∀ k (tag : Nat → Nat → Gate) (n : Nat → Nat) (f : (Nat → Nat) → Gate),
      (∀ j<k, n j≤B) →
      (∀ j<k, ∀ v≤B, holds X (tag j v) ↔ v=n j) →
      (holds X (caseMux B tag k f) ↔ holds X (f (truncate k n))) := by
  intro k
  induction k with
  | zero =>
    intro tag n f hn ht
    have he : truncate 0 n = fun _=>0 := by funext j; simp [truncate]
    rw [caseMux,he]
  | succ k ih =>
    intro tag n f hn ht
    let j : Fin (B+1) := ⟨n 0,Nat.lt_succ_of_le (hn 0 (by omega))⟩
    have htag : ∀ i : Fin (B+1), holds X (tag 0 i.val) ↔ i=j := by
      intro i
      rw [ht 0 (by omega) i.val (Nat.le_of_lt_succ i.isLt)]
      exact ⟨fun h => Fin.ext h,fun h=>congrArg Fin.val h⟩
    rw [caseMux,mux_correct X _ _ j htag]
    rw [ih (fun j v => tag (j+1) v) (fun j=>n (j+1)) _
      (fun j hj=>hn (j+1) (by omega))
      (fun j hj v hv=>ht (j+1) (by omega) v hv)]
    rw [truncate_succ]

theorem caseMux_depth (B d : Nat) : ∀ k (tag : Nat → Nat → Gate)
    (f : (Nat → Nat) → Gate),
    (∀ j v, boundedDepth d (tag j v)) →
    (∀ n, boundedDepth d (f n)) →
      boundedDepth (d+2*k) (caseMux B tag k f) := by
  intro k
  induction k with
  | zero => intro tag f ht hf; simpa [caseMux] using hf (fun _=>0)
  | succ k ih =>
    intro tag f ht hf
    have h1 : ∀ i : Fin (B+1), boundedDepth (d+2*k) (tag 0 i) :=
      fun i=>depth_le (by omega) _ (ht 0 i)
    have h2 : ∀ i : Fin (B+1), boundedDepth (d+2*k)
        (caseMux B (fun j v=>tag (j+1) v) k (fun n=>f (push i.val n))) :=
      fun i=>ih _ _ (fun j v=>ht (j+1) v) (fun n=>hf (push i.val n))
    have he : d+2*(k+1)=d+2*k+2 := by omega
    rw [he,caseMux]
    exact mux_depth _ _ h1 h2

theorem caseMux_fan (B C : Nat) (hB : B+1≤C) (h2 : 2≤C) :
    ∀ k (tag : Nat → Nat → Gate) (f : (Nat → Nat) → Gate),
      (∀ j v, fanBound C (tag j v)) →
      (∀ n, (∀ i, n i≤B) → fanBound C (f n)) →
      fanBound C (caseMux B tag k f) := by
  intro k
  induction k with
  | zero =>
    intro tag f ht hf
    exact hf _ (fun _=>Nat.zero_le B)
  | succ k ih =>
    intro tag f ht hf
    apply mux_fan _ _ hB h2
    · exact fun i => ht 0 i
    · intro i
      apply ih
      · exact fun j v=>ht (j+1) v
      · intro n hn
        apply hf
        intro j
        cases j with
        | zero => exact Nat.le_of_lt_succ i.isLt
        | succ j => exact hn j


/-- Compute the canonical length from the actual padded data bits, not
from an oracle or separately supplied length tag. -/
def lengthGate (B j v : Nat) : Gate :=
  both (if v=0 then .const true else .read j (v-1))
    (.all B (fun i=>if v≤i.val then .neg (.read j i.val) else .const true))

def Canonical (s : List Bool) : Prop := s=[] ∨ s.getLast?=some true

theorem bit_above (s : Nat → List Bool) (j i : Nat) (h : (s j).length≤i) :
    ¬ bits s j i := by simp [bits,List.getElem?_eq_none h]

theorem bit_last (s : Nat → List Bool) (j : Nat)
    (h : Canonical (s j)) (hp : 0 < (s j).length) :
    bits s j ((s j).length-1) := by
  rcases h with hg | hg
  · simp [hg] at hp
  · rw [List.getLast?_eq_getElem?] at hg
    simp [bits,hg]

theorem lengthGate_correct (s : Nat → List Bool) (B j v : Nat)
    (hc : Canonical (s j)) (hB : (s j).length≤B) (hv : v≤B) :
    holds (bits s) (lengthGate B j v) ↔ v=(s j).length := by
  rw [lengthGate,both_holds]
  change (holds (bits s) (if v=0 then .const true else .read j (v-1)) ∧
      (∀ i : Fin B, holds (bits s) (if v≤i.val then .neg (.read j i.val) else .const true))) ↔ _
  constructor
  · rintro ⟨hl,hr⟩
    by_cases hlt : v<(s j).length
    · have hi : (s j).length-1 < B := by omega
      have hv' : v≤(s j).length-1 := by omega
      have hn := hr ⟨(s j).length-1,hi⟩
      simp only [hv',if_pos,holds] at hn
      exact False.elim (hn (bit_last s j hc (by omega)))
    · by_cases hgt : (s j).length<v
      · have hne : v≠0 := by omega
        simp only [hne] at hl
        exact False.elim ((bit_above s j _ (by omega)) hl)
      · omega
  · intro h
    subst v
    constructor
    · split
      · trivial
      · exact bit_last s j hc (by omega)
    · intro i
      split
      · exact bit_above s j _ (by assumption)
      · trivial

theorem lengthGate_depth (B j v : Nat) : boundedDepth 3 (lengthGate B j v) := by
  apply both_depth
  · split <;> trivial
  · intro i
    change boundedDepth 1 (if v≤i.val then .neg (.read j i.val) else .const true)
    split <;> trivial

theorem lengthGate_fan (B C j v : Nat) (hB : B≤C) (h2 : 2≤C) :
    fanBound C (lengthGate B j v) := by
  apply both_fan h2
  · split <;> trivial
  · refine ⟨hB,?_⟩
    intro i
    change fanBound C (if v≤i.val then .neg (.read j i.val) else .const true)
    split
    · exact ⟨by omega,trivial⟩
    · trivial

theorem tv_local (t : NTerm) {k l : Nat} (hs : termScoped k l t)
    {n n' len len' : Nat → Nat} (hn : Agree k n n') (hl : Agree l len len') :
    tv n len t = tv n' len' t := by
  induction t with
  | zero | one => rfl
  | var i => exact hn i hs
  | length i => exact hl i hs
  | add a b ia ib | mul a b ia ib =>
    simp [tv,ia hs.1,ib hs.2]

theorem compile_local (p : Formula) (X : Nat → Nat → Prop) :
    ∀ {k l : Nat} {n n' len len' : Nat → Nat}, formulaScoped k l p →
      Agree k n n' → Agree l len len' →
        (holds X (compile n len p) ↔ holds X (compile n' len' p)) := by
  induction p with
  | falsum | truth => intros; rfl
  | eq a b | le a b =>
    intro k l n n' len len' hs hn hl
    simp [compile,tv_local a hs.1 hn hl,tv_local b hs.2 hn hl]
  | bit a j =>
    intro k l n n' len len' hs hn hl
    simp [compile,tv_local a hs.1 hn hl]
  | strEq i j =>
    intro k l n n' len len' hs hn hl
    simp only [compile,both_holds,holds,iff_holds]
    rw [hl i hs.1,hl j hs.2]
  | not p ih =>
    intro k l n n' len len' hs hn hl
    simp [compile,holds,ih hs hn hl]
  | and p q ip iq | or p q ip iq | implies p q ip iq =>
    intro k l n n' len len' hs hn hl
    simp [compile,both_holds,either_holds,holds,ip hs.1 hn hl,iq hs.2 hn hl]
  | allLE t p ih | someLE t p ih =>
    intro k l n n' len len' hs hn hl
    simp only [compile,holds]
    rw [tv_local t hs.1 hn hl]
    first | apply forall_congr' | apply exists_congr
    intro i
    exact ih hs.2 (agree_push hn i.val) hl

/-- Variable-numeric/length formula circuit using supplied numeric one-hot
input gates and *computed* length tags. A separate composition can supply
numeric tags from earlier selector gates. -/
def variableFormula (B k l : Nat) (nt : Nat → Nat → Gate) (p : Formula) : Gate :=
  caseMux B nt k (fun n=>caseMux B (lengthGate B) l (fun len=>compile n len p))

theorem variableFormula_correct (p : Formula) (B k l : Nat)
    (n : Nat → Nat) (s : Nat → List Bool) (nt : Nat → Nat → Gate)
    (hs : formulaScoped k l p) (hn : ∀ j<k,n j≤B)
    (hcan : ∀ j<l,Canonical (s j)) (hl : ∀ j<l,(s j).length≤B)
    (htag : ∀ j<k,∀ v≤B,holds (bits s) (nt j v) ↔ v=n j) :
    holds (bits s) (variableFormula B k l nt p) ↔ Eval raw n s p := by
  rw [variableFormula,caseMux_correct _ _ _ _ _ _ hn htag]
  rw [caseMux_correct _ _ _ _ (fun j=>(s j).length) _ hl
    (fun j hj v hv=>lengthGate_correct s B j v (hcan j hj) (hl j hj) hv)]
  rw [compile_local p (bits s) hs (trunc_agree k n) (trunc_agree l (fun j=>(s j).length))]
  exact compile_correct p n s


theorem variableFormula_depth (p : Formula) (B k l d : Nat) (nt : Nat → Nat → Gate)
    (hn : ∀ j v,boundedDepth d (nt j v)) (h3 : 3≤d) (hp : formulaDepth p≤d) :
    boundedDepth (d+2*l+2*k) (variableFormula B k l nt p) := by
  unfold variableFormula
  apply caseMux_depth
  · exact fun j v=>depth_le (by omega) _ (hn j v)
  · intro n
    apply caseMux_depth
    · exact fun j v=>depth_le h3 _ (lengthGate_depth B j v)
    · exact fun len=>depth_le hp _ (compile_depth p _ _)

theorem variableFormula_fan (p : Formula) (B k l C : Nat) (nt : Nat → Nat → Gate)
    (hn : ∀ j v,fanBound C (nt j v)) (hB : B+1≤C) (h2 : 2≤C)
    (hp : widthBound B p≤C) :
    fanBound C (variableFormula B k l nt p) := by
  unfold variableFormula
  apply caseMux_fan B C hB h2
  · exact hn
  · intro n hN
    apply caseMux_fan B C hB h2
    · exact fun j v=>lengthGate_fan B C j v (by omega) h2
    · intro len hL
      exact fan_mono hp _ (compile_fan p n len hN hL)

theorem firstGate_local (t : NTerm) (p : Formula) (X : Nat → Nat → Prop)
    {k l : Nat} {n n' len len' : Nat → Nat} (hs : formulaScoped k l (.someLE t p))
    (hn : Agree k n n') (hl : Agree l len len') (w : Nat) :
    holds X (firstGate t p n len w) ↔ holds X (firstGate t p n' len' w) := by
  simp only [firstGate,both_holds,holds,tv_local t hs.1 hn hl]
  have he := compile_local p X hs.2 (agree_push hn w) hl
  rw [he]
  apply and_congr_right; intro _; apply and_congr_right; intro _
  apply forall_congr'
  intro i
  exact not_congr (compile_local p X hs.2 (agree_push hn i.val) hl)

theorem selectGate_local (t : NTerm) (p : Formula) (X : Nat → Nat → Prop)
    {k l : Nat} {n n' len len' : Nat → Nat} (hs : formulaScoped k l (.someLE t p))
    (hn : Agree k n n') (hl : Agree l len len') (w : Nat) :
    holds X (selectGate t p n len w) ↔ holds X (selectGate t p n' len' w) := by
  by_cases hw : w=0
  · simp only [selectGate,hw,if_true,either_holds,holds]
    rw [firstGate_local t p X hs hn hl,compile_local (.someLE t p) X hs hn hl]
  · simp only [selectGate,hw,if_false]
    exact firstGate_local t p X hs hn hl w

def variableSelector (t : NTerm) (p : Formula) (B k l : Nat)
    (nt : Nat → Nat → Gate) (w : Nat) : Gate :=
  caseMux B nt k (fun n=>caseMux B (lengthGate B) l (fun len=>selectGate t p n len w))

theorem variableSelector_correct (t : NTerm) (p : Formula) (B k l : Nat)
    (n : Nat → Nat) (s : Nat → List Bool) (nt : Nat → Nat → Gate) (w : Nat)
    (hs : formulaScoped k l (.someLE t p)) (hn : ∀ j<k,n j≤B)
    (hcan : ∀ j<l,Canonical (s j)) (hl : ∀ j<l,(s j).length≤B)
    (htag : ∀ j<k,∀ v≤B,holds (bits s) (nt j v) ↔ v=n j) :
    holds (bits s) (variableSelector t p B k l nt w) ↔ select t p n s = w := by
  rw [variableSelector,caseMux_correct _ _ _ _ _ _ hn htag]
  rw [caseMux_correct _ _ _ _ (fun j=>(s j).length) _ hl
    (fun j hj v hv=>lengthGate_correct s B j v (hcan j hj) (hl j hj) hv)]
  rw [selectGate_local t p (bits s) hs (trunc_agree k n)
      (trunc_agree l (fun j=>(s j).length)) w]
  exact selectGate_correct t p n s w

theorem variableSelector_depth (t : NTerm) (p : Formula) (B k l d : Nat)
    (nt : Nat → Nat → Gate) (w : Nat)
    (hn : ∀ j v,boundedDepth d (nt j v)) (h3 : 3≤d)
    (hp : formulaDepth p+5≤d) :
    boundedDepth (d+2*l+2*k) (variableSelector t p B k l nt w) := by
  unfold variableSelector
  apply caseMux_depth
  · exact fun j v=>depth_le (by omega) _ (hn j v)
  · intro n
    apply caseMux_depth
    · exact fun j v=>depth_le h3 _ (lengthGate_depth B j v)
    · exact fun len=>depth_le hp _ (selectGate_depth t p _ _ w)


theorem firstGate_fan (t : NTerm) (p : Formula) (B C w : Nat)
    (n len : Nat → Nat) (hn : ∀ i,n i≤B) (hl : ∀ i,len i≤B)
    (h2 : 2≤C) (hw : w≤C) (hp : widthBound (B+w) p≤C) :
    fanBound C (firstGate t p n len w) := by
  apply both_fan h2
  · trivial
  · apply both_fan h2
    · apply fan_mono hp
      apply compile_fan
      · intro i; cases i with
        | zero => exact Nat.le_add_left _ _
        | succ i => exact Nat.le_trans (hn i) (Nat.le_add_right _ _)
      · exact fun i=>Nat.le_trans (hl i) (Nat.le_add_right _ _)
    · refine ⟨hw,?_⟩
      intro i
      refine ⟨by omega,?_⟩
      apply fan_mono hp
      apply compile_fan
      · intro j; cases j with
        | zero => exact Nat.le_trans (Nat.le_of_lt i.isLt) (Nat.le_add_left _ _)
        | succ j => exact Nat.le_trans (hn j) (Nat.le_add_right _ _)
      · exact fun j=>Nat.le_trans (hl j) (Nat.le_add_right _ _)

theorem selectGate_fan (t : NTerm) (p : Formula) (B C w : Nat)
    (n len : Nat → Nat) (hn : ∀ i,n i≤B) (hl : ∀ i,len i≤B)
    (h2 : 2≤C) (hw : w≤C) (hp : widthBound (B+w) p≤C)
    (hs : widthBound B (.someLE t p)≤C) :
    fanBound C (selectGate t p n len w) := by
  by_cases h : w=0
  · subst w
    unfold selectGate
    rw [if_pos rfl]
    apply either_fan h2
    · exact firstGate_fan t p B C 0 n len hn hl h2 hw hp
    · exact ⟨by omega,fan_mono hs _ (compile_fan (.someLE t p) n len hn hl)⟩
  · unfold selectGate
    rw [if_neg h]
    exact firstGate_fan t p B C w n len hn hl h2 hw hp

theorem variableSelector_fan (t : NTerm) (p : Formula) (B k l C w : Nat)
    (nt : Nat → Nat → Gate) (hn : ∀ j v,fanBound C (nt j v))
    (hB : B+1≤C) (h2 : 2≤C) (hw : w≤C)
    (hp : widthBound (B+w) p≤C) (hs : widthBound B (.someLE t p)≤C) :
    fanBound C (variableSelector t p B k l nt w) := by
  unfold variableSelector
  apply caseMux_fan B C hB h2
  · exact hn
  · intro n hN
    apply caseMux_fan B C hB h2
    · exact fun j v=>lengthGate_fan B C j v (by omega) h2
    · intro len hL
      exact selectGate_fan t p B C w n len hN hL h2 hw hp hs

/-- Actual comprehension bit at candidate coordinate w: guard w<t,
then evaluate body with w pushed onto the given number environment.
This is already the padded bit of the canonical trimmed output:
trimming does not change any data bit. -/
def compGate (t : NTerm) (p : Formula) (n len : Nat → Nat) (w : Nat) : Gate :=
  both (.const (decide (w<tv n len t))) (compile (push w n) len p)

def variableComp (t : NTerm) (p : Formula) (B k l : Nat)
    (nt : Nat → Nat → Gate) (w : Nat) : Gate :=
  caseMux B nt k (fun n=>caseMux B (lengthGate B) l (fun len=>compGate t p n len w))

theorem compGate_local (t : NTerm) (p : Formula) (X : Nat → Nat → Prop)
    {k l : Nat} {n n' len len' : Nat → Nat} (hs : formulaScoped k l (.someLE t p))
    (hn : Agree k n n') (hl : Agree l len len') (w : Nat) :
    holds X (compGate t p n len w) ↔ holds X (compGate t p n' len' w) := by
  simp [compGate,both_holds,holds,tv_local t hs.1 hn hl,
    compile_local p X hs.2 (agree_push hn w) hl]

theorem variableComp_correct (t : NTerm) (p : Formula) (B k l : Nat)
    (n : Nat → Nat) (s : Nat → List Bool) (nt : Nat → Nat → Gate) (w : Nat)
    (hs : formulaScoped k l (.someLE t p)) (hn : ∀ j<k,n j≤B)
    (hcan : ∀ j<l,Canonical (s j)) (hl : ∀ j<l,(s j).length≤B)
    (htag : ∀ j<k,∀ v≤B,holds (bits s) (nt j v) ↔ v=n j) :
    holds (bits s) (variableComp t p B k l nt w) ↔
      w<tn n s t ∧ Eval raw (push w n) s p := by
  rw [variableComp,caseMux_correct _ _ _ _ _ _ hn htag]
  rw [caseMux_correct _ _ _ _ (fun j=>(s j).length) _ hl
    (fun j hj v hv=>lengthGate_correct s B j v (hcan j hj) (hl j hj) hv)]
  rw [compGate_local t p (bits s) hs (trunc_agree k n)
      (trunc_agree l (fun j=>(s j).length)) w]
  simp [compGate,both_holds,holds,tv_correct,compile_correct]

theorem variableComp_depth (t : NTerm) (p : Formula) (B k l d : Nat)
    (nt : Nat → Nat → Gate) (w : Nat)
    (hn : ∀ j v,boundedDepth d (nt j v)) (h3 : 3≤d)
    (hp : formulaDepth p+1≤d) :
    boundedDepth (d+2*l+2*k) (variableComp t p B k l nt w) := by
  unfold variableComp
  apply caseMux_depth
  · exact fun j v=>depth_le (by omega) _ (hn j v)
  · intro n
    apply caseMux_depth
    · exact fun j v=>depth_le h3 _ (lengthGate_depth B j v)
    · intro len
      apply depth_le hp
      apply both_depth
      · cases formulaDepth p <;> trivial
      · exact compile_depth p _ _

theorem variableComp_fan (t : NTerm) (p : Formula) (B k l C w : Nat)
    (nt : Nat → Nat → Gate) (hn : ∀ j v,fanBound C (nt j v))
    (hB : B+1≤C) (h2 : 2≤C) (hp : widthBound (B+w) p≤C) :
    fanBound C (variableComp t p B k l nt w) := by
  unfold variableComp
  apply caseMux_fan B C hB h2
  · exact hn
  · intro n hN
    apply caseMux_fan B C hB h2
    · exact fun j v=>lengthGate_fan B C j v (by omega) h2
    · intro len hL
      apply both_fan h2
      · trivial
      · apply fan_mono hp
        apply compile_fan
        · intro j; cases j with
          | zero => exact Nat.le_add_left _ _
          | succ j => exact Nat.le_trans (hN j) (Nat.le_add_right _ _)
        · exact fun j=>Nat.le_trans (hL j) (Nat.le_add_right _ _)


/-- Literal one-hot representation of a numerical value. String length
is not encoded this way: its tag is computed by lengthGate. -/
def numWord (a : Nat) : List Bool := List.replicate a false ++ [true]

theorem numWord_bit (a i : Nat) :
    ((numWord a)[i]?).getD false=true ↔ i=a := by
  by_cases hi : i<a
  · simp [numWord,List.getElem?_append_left,hi,show i≠a by omega]
  · have hge : a≤i := by omega
    rw [numWord,List.getElem?_append_right (by simpa using hge),List.length_replicate]
    by_cases he : i=a
    · subst i; simp
    · have hd : i-a≥1 := by omega
      have he' : ([true] : List Bool)[i-a]? = none := List.getElem?_eq_none (by simpa using hd)
      simp [he',he]

def augmented (l : Nat) (n : Nat → Nat) (s : Nat → List Bool) (j : Nat) : List Bool :=
  if j<l then s j else numWord (n (j-l))

def numTag (l j v : Nat) : Gate := .read (l+j) v

theorem augmented_numTag (l : Nat) (n : Nat → Nat) (s : Nat → List Bool) (j v : Nat) :
    holds (bits (augmented l n s)) (numTag l j v) ↔ v=n j := by
  change bits (augmented l n s) (l+j) v ↔ _
  simp [bits,augmented,show ¬ l+j<l by omega,numWord_bit]

theorem augmented_agree (l : Nat) (n : Nat → Nat) (s : Nat → List Bool) :
    Agree l (augmented l n s) s := by
  intro i hi
  simp [augmented,hi]

theorem holds_congr (X Y : Nat → Nat → Prop)
    (h : ∀ j i,X j i ↔ Y j i) (g : Gate) : holds X g ↔ holds Y g := by
  induction g with
  | const => rfl
  | read j i => exact h j i
  | neg g ih => exact not_congr ih
  | all k f ih => exact forall_congr' ih
  | any k f ih => exact exists_congr ih

/-- All prior numerical one-hot values and prior string bits may be
circuits on a common original input. Their graph is not chosen by this
compiler: it uses exactly the supplied prior syntactic gates R. -/
theorem composedFormula_correct (X : Nat → Nat → Prop) (R : Nat → Nat → Gate)
    (p : Formula) (B k l : Nat) (n : Nat → Nat) (s : Nat → List Bool)
    (hs : formulaScoped k l p) (hn : ∀ j<k,n j≤B)
    (hcan : ∀ j<l,Canonical (s j)) (hl : ∀ j<l,(s j).length≤B)
    (hR : ∀ j i,holds X (R j i) ↔ bits (augmented l n s) j i) :
    holds X (substGate R (variableFormula B k l (numTag l) p)) ↔ Eval raw n s p := by
  rw [subst_correct,holds_congr _ _ hR]
  have ha := augmented_agree l n s
  rw [variableFormula_correct p B k l n (augmented l n s) (numTag l) hs hn
    (fun j hj=>ha j hj ▸ hcan j hj) (fun j hj=>ha j hj ▸ hl j hj)
    (fun j _ v _=>augmented_numTag l n s j v)]
  exact formula_local p hs (fun _ _=>rfl) ha

theorem composedSelector_correct (X : Nat → Nat → Prop) (R : Nat → Nat → Gate)
    (t : NTerm) (p : Formula) (B k l w : Nat) (n : Nat → Nat) (s : Nat → List Bool)
    (hs : formulaScoped k l (.someLE t p)) (hn : ∀ j<k,n j≤B)
    (hcan : ∀ j<l,Canonical (s j)) (hl : ∀ j<l,(s j).length≤B)
    (hR : ∀ j i,holds X (R j i) ↔ bits (augmented l n s) j i) :
    holds X (substGate R (variableSelector t p B k l (numTag l) w)) ↔
      select t p n s = w := by
  rw [subst_correct,holds_congr _ _ hR]
  have ha := augmented_agree l n s
  rw [variableSelector_correct t p B k l n (augmented l n s) (numTag l) w hs hn
    (fun j hj=>ha j hj ▸ hcan j hj) (fun j hj=>ha j hj ▸ hl j hj)
    (fun j _ v _=>augmented_numTag l n s j v)]
  rw [select_min_or_default,select_min_or_default]
  have ht := term_local (M:=raw) t hs.1 (n:=n) (n':=n) (fun _ _=>rfl) ha
  have ht' : tn n (augmented l n s) t = tn n s t := by
    simpa only [tn_correct] using ht
  rw [ht']
  have hg := formula_local (M:=raw) p hs.2 (n:=push w n) (n':=push w n) (fun _ _=>rfl) ha
  have he := formula_local (M:=raw) (.someLE t p) hs (n:=n) (n':=n) (fun _ _=>rfl) ha
  have hmin : (∀ j<w,¬ Eval raw (push j n) (augmented l n s) p) ↔
      (∀ j<w,¬ Eval raw (push j n) s p) := by
    apply forall_congr'
    intro j
    apply imp_congr_right
    intro _
    exact not_congr (formula_local p hs.2 (agree_push (fun _ _=>rfl) j) ha)
  rw [hg,he,hmin]

theorem composedComp_correct (X : Nat → Nat → Prop) (R : Nat → Nat → Gate)
    (t : NTerm) (p : Formula) (B k l w : Nat) (n : Nat → Nat) (s : Nat → List Bool)
    (hs : formulaScoped k l (.someLE t p)) (hn : ∀ j<k,n j≤B)
    (hcan : ∀ j<l,Canonical (s j)) (hl : ∀ j<l,(s j).length≤B)
    (hR : ∀ j i,holds X (R j i) ↔ bits (augmented l n s) j i) :
    holds X (substGate R (variableComp t p B k l (numTag l) w)) ↔
      w<tn n s t ∧ Eval raw (push w n) s p := by
  rw [subst_correct,holds_congr _ _ hR]
  have ha := augmented_agree l n s
  rw [variableComp_correct t p B k l n (augmented l n s) (numTag l) w hs hn
    (fun j hj=>ha j hj ▸ hcan j hj) (fun j hj=>ha j hj ▸ hl j hj)
    (fun j _ v _=>augmented_numTag l n s j v)]
  have ht := term_local (M:=raw) t hs.1 (n:=n) (n':=n) (fun _ _=>rfl) ha
  have ht' : tn n (augmented l n s) t = tn n s t := by
    simpa only [tn_correct] using ht
  rw [ht',formula_local p hs.2 (agree_push (fun _ _=>rfl) w) ha]


/-- Literal tree nodes, charging repeated wires/subtrees separately. -/
def nodeCount : Gate → Nat
  | .const _ | .read _ _ => 1
  | .neg g => 1+nodeCount g
  | .all _ f | .any _ f => 1+(List.ofFn (fun i=>nodeCount (f i))).sum

theorem sum_bound (xs : List Nat) (M : Nat) (h : ∀ x∈xs,x≤M) :
    xs.sum≤xs.length*M := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hx := h x (by simp)
    have hs := ih (fun y hy=>h y (by simp [hy]))
    simp only [List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem node_bound (B d : Nat) (g : Gate) (hd : boundedDepth d g)
    (hf : fanBound B g) : nodeCount g ≤ (B+1)^(d+1) := by
  induction d generalizing g with
  | zero =>
    cases g with
    | const | read => simp [nodeCount]
    | neg | all | any => exact False.elim hd
  | succ d ih =>
    have hp : 1≤(B+1)^(d+1) := Nat.pow_pos (by omega)
    cases g with
    | const | read =>
      simp only [nodeCount]
      exact Nat.pow_pos (by omega)
    | neg g =>
      have hg := ih g hd hf.2
      have ht : (B+1)^(d+1) ≤ B*((B+1)^(d+1)) :=
        by simpa using Nat.mul_le_mul_right ((B+1)^(d+1)) hf.1
      simp only [nodeCount,Nat.pow_succ] at ⊢
      calc
        1+nodeCount g ≤ (B+1)^(d+1)+B*((B+1)^(d+1)) := by omega
        _ = (B+1)^(d+1)*(B+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm B]; omega
        _ = (B+1)^d*(B+1)*(B+1) := by rw [Nat.pow_succ (B+1) d]
    | all k f | any k f =>
      let M := (B+1)^(d+1)
      have hh : ∀ x∈ List.ofFn (fun i=>nodeCount (f i)), x≤M := by
        intro x hx
        obtain ⟨i,hi⟩ := List.mem_ofFn.mp hx
        rw [← hi]
        exact ih (f i) (hd i) (hf.2 i)
      have hsum := sum_bound _ M hh
      rw [List.length_ofFn] at hsum
      have hk := Nat.mul_le_mul_right M hf.1
      change 1+(List.ofFn (fun i=>nodeCount (f i))).sum ≤ (B+1)^(d+1+1)
      rw [Nat.pow_succ]
      calc
        1+(List.ofFn (fun i=>nodeCount (f i))).sum ≤ M+B*M := by
          have hp' : 1≤M := hp
          omega
        _ = M*(B+1) := by rw [Nat.mul_add,Nat.mul_one,Nat.mul_comm B]; omega
        _ = (B+1)^(d+1)*(B+1) := rfl

#print axioms subst_correct
#print axioms subst_depth
#print axioms subst_fan
#print axioms trunc_agree
#print axioms truncate_succ
#print axioms caseMux_correct
#print axioms caseMux_depth
#print axioms caseMux_fan
#print axioms bit_above
#print axioms bit_last
#print axioms lengthGate_correct
#print axioms lengthGate_depth
#print axioms lengthGate_fan
#print axioms tv_local
#print axioms compile_local
#print axioms variableFormula_correct
#print axioms variableFormula_depth
#print axioms variableFormula_fan
#print axioms firstGate_local
#print axioms selectGate_local
#print axioms variableSelector_correct
#print axioms variableSelector_depth
#print axioms firstGate_fan
#print axioms selectGate_fan
#print axioms variableSelector_fan
#print axioms compGate_local
#print axioms variableComp_correct
#print axioms variableComp_depth
#print axioms variableComp_fan
#print axioms numWord_bit
#print axioms augmented_numTag
#print axioms augmented_agree
#print axioms holds_congr
#print axioms composedFormula_correct
#print axioms composedSelector_correct
#print axioms composedComp_correct
#print axioms sum_bound
#print axioms node_bound
end ATG.BoundedCircuitComposition
