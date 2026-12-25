import GuardedCompactEffective

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula Set
noncomputable section

abbrev RectIndex := BoxCode×BoxCode
def rectValid (r : RectIndex) : Prop :=
  0<r.1.1.2 ∧ 0<r.1.2.2 ∧ properBox r.2 ∧
  fracLT r.1.1 r.2.1 ∧ fracLT r.1.2 r.2.2

def rectRegion (r : RectIndex) : Set ResourcePoint :=
  {u | boxX r.1<u.1 ∧ boxY r.1<u.2 ∧ u∈openLower r.2}

def CEOpenRectCover (Q A : Set ResourcePoint) : Prop :=
  ∃ f : RectIndex→.Nat,Partrec f ∧ ∀ v∈Q,
    (v∉A ↔ ∃ r,rectValid r ∧ (f r).Dom ∧ v∈rectRegion r)

theorem axis_rect_touch {l h L H : ℝ} (hQ : L≤H) (hrect : l<h)
    (hl : L<h) (hh : l<H) : ∃ x,L≤x ∧ x≤H ∧ l<x ∧ x<h := by
  by_cases he : l<L
  · exact ⟨L,le_rfl,hQ,he,hl⟩
  · let x:=(l+min H h)/2
    have hlt : l<min H h := lt_min hh hrect
    have hx1 : l<x := by dsimp [x]; linarith
    have hx2 : x<min H h := by dsimp [x]; linarith
    exact ⟨x,(le_of_not_gt he).trans hx1.le,hx2.le.trans (min_le_left ..),hx1,hx2.trans_le (min_le_right ..)⟩

def rectTouch (R : RationalRect) (r : RectIndex) : Prop :=
  rectValid r ∧ fracLT R.lo.1 r.2.1 ∧ fracLT R.lo.2 r.2.2 ∧
     fracLT r.1.1 R.hi.1 ∧ fracLT r.1.2 R.hi.2

theorem rectTouch_iff (R : RationalRect) (r : RectIndex) (hv : rectValid r) :
    rectTouch R r ↔ (R.region∩rectRegion r).Nonempty := by
  obtain ⟨hl1,hl2,hh,hx,hy⟩:=hv
  obtain ⟨hh1,hh2⟩:=validBox_den _ (properBox_valid _ hh)
  obtain ⟨qLx,qLy⟩:=validBox_den R.lo R.loValid
  obtain ⟨qHx,qHy⟩:=validBox_den R.hi (properBox_valid _ R.hiValid)
  constructor
  · rintro ⟨_,h1,h2,h3,h4⟩
    obtain ⟨x,hx1,hx2,hx3,hx4⟩:=axis_rect_touch R.orderX ((fracLT_iff _ _ hl1 hh1).mp hx)
      ((fracLT_iff _ _ qLx hh1).mp h1) ((fracLT_iff _ _ hl1 qHx).mp h3)
    obtain ⟨y,hy1,hy2,hy3,hy4⟩:=axis_rect_touch R.orderY ((fracLT_iff _ _ hl2 hh2).mp hy)
      ((fracLT_iff _ _ qLy hh2).mp h2) ((fracLT_iff _ _ hl2 qHy).mp h4)
    exact ⟨(x,y),⟨⟨hx1,hx2,hy1,hy2⟩,⟨hx3,hy3,hx4,hy4⟩⟩⟩
  · rintro ⟨u,⟨h1,h2,h3,h4⟩,h5,h6,h7,h8⟩
    exact ⟨⟨hl1,hl2,hh,hx,hy⟩,
      (fracLT_iff _ _ qLx hh1).mpr (h1.trans_lt h7),
      (fracLT_iff _ _ qLy hh2).mpr (h3.trans_lt h8),
      (fracLT_iff _ _ hl1 qHx).mpr (h5.trans_le h2),
      (fracLT_iff _ _ hl2 qHy).mpr (h6.trans_le h4)⟩

theorem rect_downward (R : RationalRect) (A : Set ResourcePoint) (hU : relativeUpper R.region A)
    (r : RectIndex) (hTouch : rectTouch R r)
    (hneg : ∀ v∈R.region,v∈rectRegion r→v∉A)
    (v : ResourcePoint) (hv : v∈R.region) (hv' : v∈openLower r.2) : v∉A := by
  obtain ⟨u,hu,hu'⟩:=(rectTouch_iff R r hTouch.1).mp hTouch
  let w := pointJoin u v
  have hwQ : w∈R.region := by
    exact ⟨hu.1.trans (le_max_left ..),max_le hu.2.1 hv.2.1,hu.2.2.1.trans (le_max_left ..),max_le hu.2.2.2 hv.2.2.2⟩
  have hwR : w∈rectRegion r := by
    exact ⟨hu'.1.trans_le (le_max_left ..),hu'.2.1.trans_le (le_max_left ..),
      max_lt hu'.2.2.1 hv'.1,max_lt hu'.2.2.2 hv'.2⟩
  intro h
  exact hneg w hwQ hwR (hU.2 v h w hwQ (pointJoin_right ..))

theorem lower_cover_to_rect (R : RationalRect) (A : Set ResourcePoint)
    (h : CEOpenLowerCover R.region A) : CEOpenRectCover R.region A := by
  obtain ⟨f,hf,hf'⟩:=h
  refine ⟨fun r=>f r.2,hf.comp Computable.snd,?_⟩
  intro v hv
  constructor
  · intro h
    obtain ⟨r,hr,hd,hv'⟩:=(hf' v hv).mp h
    have hvr := (rationalRect_proper R v hv).1
    refine ⟨(((0,1),(0,1)),r),⟨by change 0<(1:Nat); decide,by change 0<(1:Nat); decide,hr,?_,?_⟩,hd,?_⟩
    · exact (fracLT_iff _ _ (by change 0<(1:Nat); decide) (validBox_den _ (properBox_valid _ hr)).1).mpr (by simpa [rate] using rate_pos hr.1 (hr.1.trans hr.2.1))
    · exact (fracLT_iff _ _ (by change 0<(1:Nat); decide) (validBox_den _ (properBox_valid _ hr)).2).mpr (by simpa [rate] using rate_pos hr.2.2.1 (hr.2.2.1.trans hr.2.2.2))
    · exact ⟨by simpa [boxX,rate] using hvr.1,by simpa [boxY,rate] using hvr.2.1,hv'⟩
  · rintro ⟨r,hr,hd,hv'⟩
    exact (hf' v hv).mpr ⟨r.2,hr.2.2.1,hd,hv'.2.2⟩

def decodeRectIndex (n : Nat) : RectIndex := (decodeBoxIndex n.unpair.1,decodeBoxIndex n.unpair.2)
def encodeRectIndex (r : RectIndex) : Nat := Nat.pair (encodeBoxIndex r.1) (encodeBoxIndex r.2)

theorem decodeRectIndex_prim : Primrec decodeRectIndex :=
  (decodeBoxIndex_prim.comp (Primrec.fst.comp Primrec.unpair)).pair
    (decodeBoxIndex_prim.comp (Primrec.snd.comp Primrec.unpair))
theorem encodeRectIndex_prim : Primrec encodeRectIndex :=
  Primrec₂.natPair.comp (encodeBoxIndex_prim.comp Primrec.fst) (encodeBoxIndex_prim.comp Primrec.snd)
theorem decode_encode_rect (r : RectIndex) : decodeRectIndex (encodeRectIndex r)=r := by
  rcases r with ⟨a,b⟩
  simp [decodeRectIndex,encodeRectIndex,Nat.unpair_pair,decode_encode_box]

theorem rect_machine_code (f : RectIndex→.Nat) (hf : Partrec f) :
    ∃ c : Nat.Partrec.Code,∀ r,((∃ k,(Nat.Partrec.Code.evaln k c (encodeRectIndex r)).isSome)↔(f r).Dom) := by
  have hg : Partrec (fun j : Nat=>f (decodeRectIndex j)) := hf.comp decodeRectIndex_prim.to_comp
  obtain ⟨c,hc⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hg)
  refine ⟨c,?_⟩
  intro r
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨y,hy⟩:=Option.isSome_iff_exists.mp hk
    have h : y∈c.eval (encodeRectIndex r) := Nat.Partrec.Code.evaln_complete.mpr ⟨k,by simp [hy]⟩
    rw [hc] at h
    simp only [decode_encode_rect] at h
    exact h.1
  · intro h
    have hh : (f r).get h∈c.eval (encodeRectIndex r) := by
      rw [hc]
      simpa only [decode_encode_rect] using Part.get_mem h
    obtain ⟨k,hk⟩:=Nat.Partrec.Code.evaln_complete.mp hh
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,hk⟩⟩

theorem rectValid_prim : PrimrecPred rectValid := by
  have hl := (Primrec.fst : Primrec (@Prod.fst BoxCode BoxCode))
  have hh := (Primrec.snd : Primrec (@Prod.snd BoxCode BoxCode))
  exact (Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp (Primrec.fst.comp hl))).and
    ((Primrec.nat_lt.comp (Primrec.const 0) (Primrec.snd.comp (Primrec.snd.comp hl))).and
      ((properBox_prim.comp hh).and
        ((fracLT_prim.comp (Primrec.fst.comp hl) (Primrec.fst.comp hh)).and
        (fracLT_prim.comp (Primrec.snd.comp hl) (Primrec.snd.comp hh)))))

theorem rectTouch_prim (R : RationalRect) : PrimrecPred (rectTouch R) := by
  have hl := (Primrec.fst : Primrec (@Prod.fst BoxCode BoxCode))
  have hh := (Primrec.snd : Primrec (@Prod.snd BoxCode BoxCode))
  exact rectValid_prim.and
    ((fracLT_prim.comp (Primrec.const R.lo.1) (Primrec.fst.comp hh)).and
      ((fracLT_prim.comp (Primrec.const R.lo.2) (Primrec.snd.comp hh)).and
       ((fracLT_prim.comp (Primrec.fst.comp hl) (Primrec.const R.hi.1)).and
        (fracLT_prim.comp (Primrec.snd.comp hl) (Primrec.const R.hi.2)))))

instance (r : RectIndex) : Decidable (rectValid r) := by
  unfold rectValid properBox
  infer_instance
instance (R : RationalRect) (r : RectIndex) : Decidable (rectTouch R r) := by
  unfold rectTouch
  infer_instance

def lowerCoverSearch (c : Nat.Partrec.Code) (R : RationalRect) (b : BoxCode) (j : Nat) : Option Nat :=
  let r := (decodeBoxIndex j.unpair.1,b)
  if rectTouch R r ∧ (Nat.Partrec.Code.evaln j.unpair.2 c (encodeRectIndex r)).isSome
  then some 0 else none

theorem lowerCoverSearch_prim (c : Nat.Partrec.Code) (R : RationalRect) : Primrec₂ (lowerCoverSearch c R) := by
  let X := BoxCode×Nat
  have hb : Primrec (@Prod.fst BoxCode Nat) := Primrec.fst
  have hj : Primrec (@Prod.snd BoxCode Nat) := Primrec.snd
  have hi := Primrec.fst.comp (Primrec.unpair.comp hj)
  have ht := Primrec.snd.comp (Primrec.unpair.comp hj)
  have hr := (decodeBoxIndex_prim.comp hi).pair hb
  have he := Nat.Partrec.Code.primrec_evaln.comp ((ht.pair (Primrec.const c)).pair (encodeRectIndex_prim.comp hr))
  have hsome : PrimrecPred (fun x : X=>(Nat.Partrec.Code.evaln x.2.unpair.2 c (encodeRectIndex (decodeBoxIndex x.2.unpair.1,x.1))).isSome) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp he).of_eq (fun _=>by simp))
  exact Primrec.ite (((rectTouch_prim R).comp hr).and hsome) (Primrec.const _) (Primrec.const _)

theorem rect_cover_to_lower (R : RationalRect) (A : Set ResourcePoint)
    (hU : relativeUpper R.region A) (h : CEOpenRectCover R.region A) : CEOpenLowerCover R.region A := by
  obtain ⟨f,hf,hf'⟩:=h
  obtain ⟨c,hc⟩:=rect_machine_code f hf
  refine ⟨fun b=>Nat.rfindOpt (lowerCoverSearch c R b),
    Partrec.rfindOpt (lowerCoverSearch_prim c R).to_comp,?_⟩
  intro v hv
  constructor
  · intro hn
    obtain ⟨r,hr,hdom,hv'⟩:=(hf' v hv).mp hn
    have ht:rectTouch R r := (rectTouch_iff R r hr).mpr ⟨v,hv,hv'⟩
    obtain ⟨k,hk⟩:=(hc r).mpr hdom
    refine ⟨r.2,hr.2.2.1,Nat.rfindOpt_dom.mpr ?_,hv'.2.2⟩
    exact ⟨Nat.pair (encodeBoxIndex r.1) k,0,by
      simp [lowerCoverSearch,Nat.unpair_pair,decode_encode_box,ht,hk]⟩
  · rintro ⟨b,hb,hdom,hv'⟩
    obtain ⟨j,a,hj⟩:=Nat.rfindOpt_dom.mp hdom
    unfold lowerCoverSearch at hj
    dsimp only at hj
    split at hj
    · rename_i hh
      let r := (decodeBoxIndex j.unpair.1,b)
      have htouch : rectTouch R r := hh.1
      have hfr := (hc r).mp ⟨j.unpair.2,hh.2⟩
      exact rect_downward R A hU r htouch
        (fun w hw hw'=> (hf' w hw).mpr ⟨r,htouch.1,hfr,hw'⟩) v hv hv'
    · simp at hj

theorem compact_effective_rect_iff (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    (R : RationalRect) (A : Set ResourcePoint) (hA : IsCompact A) (hAn : A.Nonempty)
    (hU : relativeUpper R.region A)
    (hComplete : ∀ T : Theory,semanticClosed T=syntacticClosed T)
    (hEnum : ∀ T : Theory,GodelEnumerable T→GodelEnumerable (syntacticClosed T)) :
    (∃ T : Theory,GodelEnumerable T ∧ syntacticClosed T=compactCommon p q A) ↔
      CEOpenRectCover R.region A :=
  (compact_effective_lower_iff p q hpq R A hA hAn hU hComplete hEnum).trans
    ⟨lower_cover_to_rect R A,rect_cover_to_lower R A hU⟩

#print axioms rectTouch_iff
#print axioms rect_downward
#print axioms lower_cover_to_rect
#print axioms rect_machine_code
#print axioms lowerCoverSearch_prim
#print axioms rect_cover_to_lower
#print axioms compact_effective_rect_iff
end
end ATG.GuardedResourcePrograms
