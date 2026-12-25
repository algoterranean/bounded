import GuardedCompactBoxes
import GuardedParetoApproximation

namespace ATG.GuardedResourcePrograms
open ATGPaperIII Set
noncomputable section

structure RationalRect where
  lo : BoxCode
  hi : BoxCode
  loValid : validBox lo
  hiValid : properBox hi
  orderX : boxX lo≤boxX hi
  orderY : boxY lo≤boxY hi

def RationalRect.region (R : RationalRect) : Set ResourcePoint :=
  {u | boxX R.lo≤u.1 ∧ u.1≤boxX R.hi ∧ boxY R.lo≤u.2 ∧ u.2≤boxY R.hi}

def fracLE (u v : Nat×Nat) : Prop := u.1*v.2≤v.1*u.2

instance (u v : Nat×Nat) : Decidable (fracLE u v) := by
  unfold fracLE; infer_instance

theorem fracLE_iff (u v : Nat×Nat) (hu : 0<u.2) (hv : 0<v.2) :
    fracLE u v ↔ rate u.1 u.2≤rate v.1 v.2 := (rate_le_iff hu hv).symm

def clipFrac (r hi : Nat×Nat) : Nat×Nat := if fracLE r hi then r else hi
def clipBox (R : RationalRect) (r : BoxCode) : BoxCode :=
  (clipFrac r.1 R.hi.1,clipFrac r.2 R.hi.2)
def boxPoint (r : BoxCode) : ResourcePoint := (boxX r,boxY r)
def rawBoxEmpty (R : RationalRect) (r : BoxCode) : Prop :=
  ¬fracLE R.lo.1 r.1 ∨ ¬fracLE R.lo.2 r.2

instance (R : RationalRect) (r : BoxCode) : Decidable (rawBoxEmpty R r) := by
  unfold rawBoxEmpty; infer_instance

theorem validBox_den (r : BoxCode) (hr : validBox r) : 0<r.1.2 ∧ 0<r.2.2 :=
  ⟨hr.1.trans_le hr.2.1,hr.2.2.1.trans_le hr.2.2.2⟩

theorem properBox_valid (r : BoxCode) (hr : properBox r) : validBox r :=
  ⟨hr.1,hr.2.1.le,hr.2.2.1,hr.2.2.2.le⟩

theorem clipFrac_rate (r hi : Nat×Nat) (hr : 0<r.2) (hh : 0<hi.2) :
    rate (clipFrac r hi).1 (clipFrac r hi).2=min (rate r.1 r.2) (rate hi.1 hi.2) := by
  unfold clipFrac
  split
  · rename_i h
    exact (min_eq_left ((fracLE_iff r hi hr hh).mp h)).symm
  · rename_i h
    exact (min_eq_right (le_of_not_ge (fun hle=>h ((fracLE_iff r hi hr hh).mpr hle)))).symm

theorem clipBox_rates (R : RationalRect) (r : BoxCode) (hr : validBox r) :
    boxX (clipBox R r)=min (boxX r) (boxX R.hi) ∧
    boxY (clipBox R r)=min (boxY r) (boxY R.hi) := by
  have h1 := validBox_den r hr
  have h2 := validBox_den R.hi (properBox_valid _ R.hiValid)
  exact ⟨clipFrac_rate _ _ h1.1 h2.1,clipFrac_rate _ _ h1.2 h2.2⟩

theorem clipBox_den (R : RationalRect) (r : BoxCode) (hr : validBox r) :
    0<(clipBox R r).1.2 ∧ 0<(clipBox R r).2.2 := by
  obtain ⟨h1,h2⟩:=validBox_den r hr
  obtain ⟨h3,h4⟩:=validBox_den R.hi (properBox_valid _ R.hiValid)
  change 0<(clipFrac r.1 R.hi.1).2 ∧ 0<(clipFrac r.2 R.hi.2).2
  constructor <;> unfold clipFrac <;> split <;> assumption

theorem rawBoxEmpty_iff (R : RationalRect) (r : BoxCode) (hr : validBox r) :
    rawBoxEmpty R r ↔ boxX r<boxX R.lo ∨ boxY r<boxY R.lo := by
  obtain ⟨h1,h2⟩:=validBox_den r hr
  obtain ⟨h3,h4⟩:=validBox_den R.lo R.loValid
  unfold rawBoxEmpty
  rw [fracLE_iff _ _ h3 h1,fracLE_iff _ _ h4 h2]
  simp [boxX,boxY,not_le]

theorem cornerInRegion (R : RationalRect) (r : BoxCode) (hr : validBox r)
    (he : ¬rawBoxEmpty R r) : boxPoint (clipBox R r)∈R.region := by
  rw [rawBoxEmpty_iff R r hr] at he
  push_neg at he
  obtain ⟨h1,h2⟩:=clipBox_rates R r hr
  change boxX R.lo≤boxX (clipBox R r) ∧ boxX (clipBox R r)≤boxX R.hi ∧
      boxY R.lo≤boxY (clipBox R r) ∧ boxY (clipBox R r)≤boxY R.hi
  rw [h1,h2]
  exact ⟨le_min he.1 R.orderX,min_le_right ..,le_min he.2 R.orderY,min_le_right ..⟩

/-- For an upper family in a rational rectangle, a box misses it iff
    either the box is empty in the rectangle or the clipped upper corner
    is outside the family. This is the exact geometric decision needed
    for converting open negative information to closed-box avoidance. -/
theorem boxAvoid_corner (R : RationalRect) (A : Set ResourcePoint) (hU : relativeUpper R.region A)
    (r : BoxCode) (hr : validBox r) :
    boxAvoid A r ↔ rawBoxEmpty R r ∨ boxPoint (clipBox R r)∉A := by
  obtain ⟨h1,h2⟩:=clipBox_rates R r hr
  constructor
  · intro h
    right
    intro hu
    have hp := h _ hu
    change boxX r<boxX (clipBox R r) ∨ boxY r<boxY (clipBox R r) at hp
    rw [h1,h2] at hp
    exact hp.elim (not_lt_of_ge (min_le_left ..)) (not_lt_of_ge (min_le_left ..))
  · rintro (he|hc) u hu
    · rcases (rawBoxEmpty_iff R r hr).mp he with h|h
      · exact Or.inl (h.trans_le (hU.1 hu).1)
      · exact Or.inr (h.trans_le (hU.1 hu).2.2.1)
    · by_contra! hbad
      have huQ := hU.1 hu
      have he : ¬rawBoxEmpty R r := by
        rw [rawBoxEmpty_iff R r hr]
        rintro (h|h)
        · exact (not_lt_of_ge (huQ.1.trans hbad.1)) h
        · exact (not_lt_of_ge (huQ.2.2.1.trans hbad.2)) h
      apply hc
      apply hU.2 u hu _ (cornerInRegion R r hr he)
      change u.1≤boxX (clipBox R r) ∧ u.2≤boxY (clipBox R r)
      rw [h1,h2]
      exact ⟨le_min hbad.1 huQ.2.1,le_min hbad.2 huQ.2.2.2⟩

def decodeBoxIndex (n : Nat) : BoxCode := (n.unpair.1.unpair,n.unpair.2.unpair)
def encodeBoxIndex (r : BoxCode) : Nat :=
  Nat.pair (Nat.pair r.1.1 r.1.2) (Nat.pair r.2.1 r.2.2)

theorem decodeBoxIndex_prim : Primrec decodeBoxIndex :=
  (Primrec.unpair.comp (Primrec.fst.comp Primrec.unpair)).pair
    (Primrec.unpair.comp (Primrec.snd.comp Primrec.unpair))

theorem encodeBoxIndex_prim : Primrec encodeBoxIndex :=
  Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst))
    (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))

theorem decode_encode_box (r : BoxCode) : decodeBoxIndex (encodeBoxIndex r)=r := by
  rcases r with ⟨⟨a,d⟩,c,e⟩
  simp [decodeBoxIndex,encodeBoxIndex,Nat.unpair_pair]

theorem box_machine_code (f : BoxCode→.Nat) (hf : Partrec f) :
    ∃ c : Nat.Partrec.Code,∀ r,((∃ k,(Nat.Partrec.Code.evaln k c (encodeBoxIndex r)).isSome)↔(f r).Dom) := by
  have hg : Partrec (fun j : Nat=>f (decodeBoxIndex j)) := hf.comp decodeBoxIndex_prim.to_comp
  obtain ⟨c,hc⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨c,?_⟩
  intro r
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨y,hy⟩:=Option.isSome_iff_exists.mp hk
    have h : y∈c.eval (encodeBoxIndex r) := Nat.Partrec.Code.evaln_complete.mpr ⟨k,by simp [hy]⟩
    rw [hc] at h
    simp only [decode_encode_box] at h
    exact h.1
  · intro h
    have hh : (f r).get h∈c.eval (encodeBoxIndex r) := by
      rw [hc]
      simpa only [decode_encode_box] using Part.get_mem h
    obtain ⟨k,hk⟩:=Nat.Partrec.Code.evaln_complete.mp hh
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,hk⟩⟩

theorem fracLE_prim : PrimrecRel fracLE :=
  Primrec.nat_le.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))

theorem clipFrac_prim (hi : Nat×Nat) : Primrec (fun r=>clipFrac r hi) :=
  Primrec.ite (fracLE_prim.comp Primrec.id (Primrec.const hi)) Primrec.id (Primrec.const hi)

theorem clipBox_prim (R : RationalRect) : Primrec (clipBox R) :=
  ((clipFrac_prim R.hi.1).comp Primrec.fst).pair ((clipFrac_prim R.hi.2).comp Primrec.snd)

theorem rawBoxEmpty_prim (R : RationalRect) : PrimrecPred (rawBoxEmpty R) :=
  ((fracLE_prim.comp (Primrec.const R.lo.1) Primrec.fst).not).or
    ((fracLE_prim.comp (Primrec.const R.lo.2) Primrec.snd).not)

theorem properBox_prim : PrimrecPred properBox :=
  (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.fst)).and
    ((Primrec.nat_lt.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.fst)).and
      ((Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp Primrec.snd)).and
        (Primrec.nat_lt.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd))))

def fracLT (u v : Nat×Nat) : Prop := u.1*v.2<v.1*u.2
instance (u v : Nat×Nat) : Decidable (fracLT u v) := by unfold fracLT; infer_instance
theorem fracLT_prim : PrimrecRel fracLT :=
  Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))
theorem fracLT_iff (u v : Nat×Nat) (hu : 0<u.2) (hv : 0<v.2) :
    fracLT u v ↔ rate u.1 u.2<rate v.1 v.2 := (rate_lt_iff hu hv).symm

def properBoxTest (r : BoxCode) : Bool := decide (0<r.1.1 ∧ r.1.1<r.1.2 ∧ 0<r.2.1 ∧ r.2.1<r.2.2)

def boxCoverSearch (c : Nat.Partrec.Code) (R : RationalRect) (r : BoxCode) (j : Nat) : Option Nat :=
  let b:=decodeBoxIndex j.unpair.1
  let w:=clipBox R r
  if rawBoxEmpty R r then some 0
  else if properBoxTest b=true ∧ fracLT w.1 b.1 ∧ fracLT w.2 b.2 ∧
      (Nat.Partrec.Code.evaln j.unpair.2 c j.unpair.1).isSome then some 0 else none

theorem boxCoverSearch_prim (c : Nat.Partrec.Code) (R : RationalRect) : Primrec₂ (boxCoverSearch c R) := by
  let X := BoxCode×Nat
  have harg : Primrec (@Prod.fst BoxCode Nat) := Primrec.fst
  have hj : Primrec (@Prod.snd BoxCode Nat) := Primrec.snd
  have hidx := Primrec.fst.comp (Primrec.unpair.comp hj)
  have htm := Primrec.snd.comp (Primrec.unpair.comp hj)
  have hb := decodeBoxIndex_prim.comp hidx
  have hw := (clipBox_prim R).comp harg
  have hp : PrimrecPred (fun x : X=>properBoxTest (decodeBoxIndex x.2.unpair.1)=true) := by
    have hp' := properBox_prim.comp hb
    exact hp'.of_eq (fun x=>by simp [properBoxTest,properBox])
  have hlt₁ := fracLT_prim.comp (Primrec.fst.comp hw) (Primrec.fst.comp hb)
  have hlt₂ := fracLT_prim.comp (Primrec.snd.comp hw) (Primrec.snd.comp hb)
  have he := Nat.Partrec.Code.primrec_evaln.comp ((htm.pair (Primrec.const c)).pair hidx)
  have he' : PrimrecPred (fun x : X=>(Nat.Partrec.Code.evaln x.2.unpair.2 c x.2.unpair.1).isSome) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp he).of_eq (fun _=>by simp))
  exact Primrec.ite ((rawBoxEmpty_prim R).comp harg) (Primrec.const _)
    (Primrec.ite (hp.and (hlt₁.and (hlt₂.and he'))) (Primrec.const _) (Primrec.const _))

theorem cover_open_recovers_boxes (R : RationalRect) (A : Set ResourcePoint)
    (hU : relativeUpper R.region A) (h : CEOpenLowerCover R.region A) : CEBoxAvoid A := by
  obtain ⟨f,hf,hf'⟩:=h
  obtain ⟨c,hc⟩:=box_machine_code f hf
  refine ⟨fun r=>Nat.rfindOpt (boxCoverSearch c R r),
    Partrec.rfindOpt (boxCoverSearch_prim c R).to_comp,?_⟩
  intro r hr
  rw [boxAvoid_corner R A hU r hr]
  by_cases he : rawBoxEmpty R r
  · have hh : (Nat.rfindOpt (boxCoverSearch c R r)).Dom :=
      Nat.rfindOpt_dom.mpr ⟨0,0,by simp [boxCoverSearch,he]⟩
    simp [he,hh]
  · simp only [he,false_or]
    have hcQ := cornerInRegion R r hr he
    obtain ⟨hw1,hw2⟩:=clipBox_den R r hr
    rw [hf' _ hcQ,Nat.rfindOpt_dom]
    constructor
    · rintro ⟨j,a,hj⟩
      unfold boxCoverSearch at hj
      simp only [if_neg he] at hj
      split at hj
      · rename_i hh
        let b:=decodeBoxIndex j.unpair.1
        have hbp : properBox b := by simpa [b,properBoxTest,properBox] using hh.1
        obtain ⟨hb1,hb2⟩:=validBox_den b (properBox_valid b hbp)
        have hw : (clipBox R r).1.1*(b.1.2)<b.1.1*(clipBox R r).1.2 := hh.2.1
        have hx : boxPoint (clipBox R r)∈openLower b :=
          ⟨(fracLT_iff _ _ hw1 hb1).mp hh.2.1,(fracLT_iff _ _ hw2 hb2).mp hh.2.2.1⟩
        have henc : encodeBoxIndex b=j.unpair.1 := by
          simp [b,encodeBoxIndex,decodeBoxIndex,Nat.pair_unpair]
        exact ⟨b,hbp,(hc b).mp ⟨j.unpair.2,by rw [henc]; exact hh.2.2.2⟩,hx⟩
      · simp at hj
    · rintro ⟨b,hbp,hdom,hx⟩
      obtain ⟨k,hk⟩ := (hc b).mpr hdom
      obtain ⟨hb1,hb2⟩:=validBox_den b (properBox_valid b hbp)
      have hh1 : fracLT (clipBox R r).1 b.1 := (fracLT_iff _ _ hw1 hb1).mpr hx.1
      have hh2 : fracLT (clipBox R r).2 b.2 := (fracLT_iff _ _ hw2 hb2).mpr hx.2
      have htest : properBoxTest b=true := by simpa [properBoxTest,properBox] using hbp
      refine ⟨Nat.pair (encodeBoxIndex b) k,0,?_⟩
      simp [boxCoverSearch,Nat.unpair_pair,decode_encode_box,he,htest,hh1,hh2,hk]


#print axioms clipBox_rates
#print axioms boxAvoid_corner
#print axioms box_machine_code
#print axioms boxCoverSearch_prim
#print axioms cover_open_recovers_boxes
end
end ATG.GuardedResourcePrograms
