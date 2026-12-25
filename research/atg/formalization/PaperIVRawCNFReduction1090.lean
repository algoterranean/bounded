import PaperIVRawCNFRows1090

namespace ATG.PaperIVRawCNF1090
open scoped BigOperators
open ATG.BinaryPVCut ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1077
open ATG.PaperIVCoordinate1087 ATG.PaperIVCoordinate1088
open ATG.PaperIVDecimalEmit1088 ATG.PaperIVCNFEmit1088
set_option linter.unusedSectionVars false

theorem strictRawCNF_sound (xs : List Bool) (r : RawCNF)
    (h : (strictRawCNF xs).1=some r) :
    r.n+r.m≤xs.length ∧ r.codes.length=r.m*3 ∧
      (∀ v∈r.codes,v<2*r.n) ∧ (∀ w∈r.words,w.length=2*r.n+1) ∧
      r.interp=sourceDecode xs := by
  have hExact := (strictRawCNF_exact xs).1
  rw [h] at hExact
  unfold strictRawCNF at h
  dsimp only at h
  cases hp : (rawCNFRead xs).1 with
  | none=>simp [hp] at h
  | some a=>
    by_cases ha : (allBelowPass (counterRun (2*a.n+1) (2*a.n)).bits a.words).1=true
    · simp [hp,ha] at h
      subst r
      obtain ⟨hn,hlen,hw⟩:=rawCNFRead_width xs a hp
      have hb := (validation_exact xs a hp).1.mp ha
      exact ⟨hn,by simp [RawCNF.codes,hlen],hb,hw,hExact⟩
    · have hb : (allBelowPass (counterRun (2*a.n+1) (2*a.n)).bits a.words).1=false := Bool.eq_false_of_not_eq_true ha
      simp [hp,hb] at h

/-- Total raw source reduction, including malformed source behavior.
All actual output digits come from raw literal comparison scans. -/
def rawReduction (xs : List Bool) : List Bool :=
  match (strictRawCNF xs).1 with
  | none=>[]
  | some r=>rawEmitted r

theorem rawReduction_exact (xs : List Bool) : rawReduction xs=reduction xs := by
  have he := (strictRawCNF_exact xs).1
  unfold rawReduction reduction
  cases h : (strictRawCNF xs).1 with
  | none=>rw [h] at he; simp [←he]
  | some r=>
    obtain ⟨hn,hlen,hb,hw,hi⟩ := strictRawCNF_sound xs r h
    rw [←hi]
    change rawEmitted r = _
    rw [rawEmitted_exact r hlen hb hw]
    unfold RawCNF.interp
    rw [dif_pos ⟨hlen,hb⟩]

/-- Ticks for generating one row from the raw source bit words:
candidate generation, each literal scan along its actual word offset,
unary variable-column scans, and fixed control/copy allowance per column. -/
def variableTicks (r : RawCNF) (i : Fin r.n) (s : Bool) : Nat :=
  let c:=counterRun (2*r.n+1) (2*i.val+s.toNat)
  c.ticks + (∑ j : Fin r.n, (unaryEqual i.val j.val).2) +
    (∑ j : Fin r.m,(clauseDigitPass (2*r.n+1) r.words c.bits j.val).2) +
    4*(r.n+r.m+1)

def slackTicks (n m : Nat) (i : Fin m) : Nat :=
  n+(∑ j : Fin m,(unaryEqual j.val i.val).2)+4*(n+m+1)

def rawDigitsTicks (r : RawCNF) (i : Fin ((r.n+r.n)+(r.m+r.m))) : Nat :=
  Fin.addCases (Fin.addCases (fun j=>variableTicks r j true) (fun j=>variableTicks r j false))
    (Fin.addCases (fun j=>slackTicks r.n r.m j) (fun j=>slackTicks r.n r.m j)) i

theorem variableTicks_bound (r : RawCNF) (hlen : r.codes.length=r.m*3)
    (hb : ∀ x∈r.codes,x<2*r.n) (hw : ∀ w∈r.words,w.length=2*r.n+1)
    (i : Fin r.n) (s : Bool) (L : Nat) (hL : r.n+r.m≤L) :
    variableTicks r i s≤100*(L+1)^3 := by
  have hi : i.val<r.n := i.isLt
  have hs1 : s.toNat≤1 := by cases s <;> decide
  have hs : 2*i.val+s.toNat<2^(2*r.n+1) :=
    (literalCode_lt (i,s)).trans (by have hh := (Nat.lt_two_pow_self : 2*r.n+1<2^(2*r.n+1));omega)
  obtain ⟨hC,hT⟩ := counterRun_exact (2*r.n+1) (2*i.val+s.toNat) (by omega) hs
  have hCT : (counterRun (2*r.n+1) (2*i.val+s.toNat)).ticks ≤ 25*(L+1)^2 := by
    have hmul : (4*(2*r.n+1+1)+1)*(2*i.val+s.toNat)≤(8*L+9)*(2*L) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hvar : (∑ j : Fin r.n, (unaryEqual i.val j.val).2)≤r.n*(L+1) := by
    calc
      _ ≤ ∑ _ : Fin r.n, (L+1) := Finset.sum_le_sum (fun (j : Fin r.n) _=>
        (unaryEqual_exact i.val j.val).2.trans (by omega))
      _=r.n*(L+1) := by simp
  have hcell (j : Fin r.m) (k : Fin 3) :
      (literalPass (2*r.n+1) r.words (word (2*r.n+1) (literalCode (i,s))) j.val k.val).2≤17*(L+1)^2 := by
    have h:= (literalPass_exact r hlen hb hw i s j k).2
    have hj := j.isLt
    have hk := k.isLt
    have hmul : 2*(2*r.n+1+1)*(3*j.val+k.val+1)≤4*(L+1)*(3*L+3) :=
      Nat.mul_le_mul (by omega) (by omega)
    nlinarith
  have hclause (j : Fin r.m) :
      (clauseDigitPass (2*r.n+1) r.words (counterRun (2*r.n+1) (2*i.val+s.toNat)).bits j.val).2≤54*(L+1)^2 := by
    rw [hC]
    change (clauseDigitPass (2*r.n+1) r.words (word (2*r.n+1) (literalCode (i,s))) j.val).2≤_
    unfold clauseDigitPass
    dsimp only
    have h0 := hcell j 0
    have h1 := hcell j 1
    have h2 := hcell j 2
    norm_num at h0 h1 h2
    have hpos : 1≤(L+1)^2 := Nat.one_le_pow _ _ (by omega)
    omega
  have hsum : (∑ j : Fin r.m,(clauseDigitPass (2*r.n+1) r.words
      (counterRun (2*r.n+1) (2*i.val+s.toNat)).bits j.val).2)≤r.m*(54*(L+1)^2) := by
    calc
      _ ≤ ∑ _ : Fin r.m, 54*(L+1)^2 := Finset.sum_le_sum (fun j _=>hclause j)
      _=_ := by simp
  have hvar' : r.n*(L+1)≤ L*(L+1) := Nat.mul_le_mul_right _ (by omega)
  have hsum' : r.m*(54*(L+1)^2)≤L*(54*(L+1)^2) := Nat.mul_le_mul_right _ (by omega)
  unfold variableTicks
  dsimp only
  nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)]

theorem slackTicks_bound (n m L : Nat) (i : Fin m) (hL : n+m≤L) :
    slackTicks n m i≤100*(L+1)^3 := by
  have hsum : (∑ j : Fin m,(unaryEqual j.val i.val).2)≤m*(L+1) := by
    calc
      _ ≤ ∑ _ : Fin m, (L+1) := Finset.sum_le_sum (fun (j : Fin m) _=>
        (unaryEqual_exact j.val i.val).2.trans (by have h:=j.isLt;omega))
      _=_ := by simp
  have hmul := Nat.mul_le_mul_right (L+1) (show m≤L by omega)
  unfold slackTicks
  nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3)]

theorem rawDigitsTicks_bound (r : RawCNF) (hlen : r.codes.length=r.m*3)
    (hb : ∀ x∈r.codes,x<2*r.n) (hw : ∀ w∈r.words,w.length=2*r.n+1)
    (L : Nat) (hL : r.n+r.m≤L) (i : Fin ((r.n+r.n)+(r.m+r.m))) :
    rawDigitsTicks r i≤100*(L+1)^3 := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a; simpa only [rawDigitsTicks,Fin.addCases_left,Fin.addCases_right] using variableTicks_bound r hlen hb hw a true L hL
    · intro a; simpa only [rawDigitsTicks,Fin.addCases_left,Fin.addCases_right] using variableTicks_bound r hlen hb hw a false L hL
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a; simpa only [rawDigitsTicks,Fin.addCases_left,Fin.addCases_right] using slackTicks_bound r.n r.m L a hL
    · intro a; simpa only [rawDigitsTicks,Fin.addCases_left,Fin.addCases_right] using slackTicks_bound r.n r.m L a hL

def rawEmitTicks (r : RawCNF) : Nat :=
  (∑ i, rawDigitsTicks r i) + (targetRun r.n r.m).ticks+
  (List.ofFn (fun i=> (decimalRun (4*(r.n+r.m)+1) (rawDigits r i)).ticks)).sum+
  (rawEmitted r).length+1

theorem rawEmitTicks_bound (r : RawCNF) (hlen : r.codes.length=r.m*3)
    (hb : ∀ x∈r.codes,x<2*r.n) (hw : ∀ w∈r.words,w.length=2*r.n+1)
    (L : Nat) (hL : r.n+r.m≤L) :
    rawEmitTicks r≤500*(L+1)^4 := by
  let F := fromCodes r.n r.m r.codes hlen hb
  have hsum : (∑ i,rawDigitsTicks r i)≤(2*(r.n+r.m))*(100*(L+1)^3) := by
    calc
      _ ≤ ∑ _ : Fin ((r.n+r.n)+(r.m+r.m)),100*(L+1)^3 := Finset.sum_le_sum (fun i _=>rawDigitsTicks_bound r hlen hb hw L hL i)
      _=_ := by simp; ring
  have he : (fun i=>(decimalRun (4*(r.n+r.m)+1) (rawDigits r i)).ticks)=
      fun i=>(rowRun F i).ticks := by
    funext i
    rw [rawDigits_exact r hlen hb hw]
    rfl
  have hE := rawEmitted_exact r hlen hb hw
  have hE' : rawEmitted r=emitted F := hE.trans (emitted_exact F).symm
  unfold rawEmitTicks
  rw [he,hE']
  have htime := emitTicks_bound F
  change (targetRun r.n r.m).ticks+(List.ofFn (fun i=>(rowRun F i).ticks)).sum+(emitted F).length+1 ≤ _ at htime
  have hm := Nat.mul_le_mul_right (100*(L+1)^3) (show 2*(r.n+r.m)≤2*L by omega)
  have hp := Nat.pow_le_pow_left (show r.n+r.m+1≤L+1 by omega) 3
  have htime' : (targetRun r.n r.m).ticks+(List.ofFn (fun i=>(rowRun F i).ticks)).sum+(emitted F).length+1 ≤ 200*(L+1)^3 :=
    htime.trans (Nat.mul_le_mul_left _ hp)
  have hprod : 2*(r.n+r.m)*(100*(L+1)^3)≤200*L*(L+1)^3 := by nlinarith
  nlinarith [Nat.zero_le (L^2),Nat.zero_le (L^3),Nat.zero_le (L^4)]

def rawReductionTicks (xs : List Bool) : Nat :=
  let p:=strictRawCNF xs
  match p.1 with
  | none=>p.2+1
  | some r=>p.2+rawEmitTicks r+1

/-- End-to-end raw source parsing, exact invalid rejection, source bit
digit generation and checked decimal emission. This is a compositional
bit-pass count; no physical native machine clock is asserted. -/
theorem rawReduction_polynomial (xs : List Bool) :
    rawReduction xs=reduction xs ∧ rawReductionTicks xs≤600*(xs.length+1)^4 := by
  refine ⟨rawReduction_exact xs,?_⟩
  have hP := (strictRawCNF_exact xs).2
  unfold rawReductionTicks
  dsimp only
  cases h : (strictRawCNF xs).1 with
  | none=>have hpos : 1≤(xs.length+1)^2 := Nat.one_le_pow _ _ (by omega); nlinarith
  | some r=>
    obtain ⟨hn,hlen,hb,hw,hI⟩ := strictRawCNF_sound xs r h
    have hE := rawEmitTicks_bound r hlen hb hw xs.length hn
    change (strictRawCNF xs).2+rawEmitTicks r+1 ≤ 600*(xs.length+1)^4
    have hpow : (xs.length+1)^2≤(xs.length+1)^4 := Nat.pow_le_pow_right (by omega) (by decide)
    have hone : 1≤(xs.length+1)^4 := Nat.one_le_pow _ _ (by omega)
    omega

#print axioms strictRawCNF_sound
#print axioms rawReduction_exact
#print axioms variableTicks_bound
#print axioms slackTicks_bound
#print axioms rawDigitsTicks_bound
#print axioms rawEmitTicks_bound
#print axioms rawReduction_polynomial
end ATG.PaperIVRawCNF1090
