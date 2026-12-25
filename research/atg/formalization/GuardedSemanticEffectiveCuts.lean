import GuardedEffectiveCuts

namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

def semanticLargerSearch (c : Nat.Partrec.Code) (m : Nat) (ad : Nat×Nat) (j : Nat) : Option Nat :=
  let uv := j.unpair.1.unpair
  if 0<uv.1 ∧ uv.1<uv.2 ∧ ad.1*uv.2<uv.1*ad.2 ∧
      probeSearch c m uv j.unpair.2=some 0 then some 0 else none

theorem semanticLargerSearch_prim (c : Nat.Partrec.Code) (m : Nat) :
    Primrec₂ (semanticLargerSearch c m) := by
  let ctx := (Nat×Nat)×Nat
  have had : Primrec (@Prod.fst (Nat×Nat) Nat) := Primrec.fst
  have hj : Primrec (@Prod.snd (Nat×Nat) Nat) := Primrec.snd
  have huvp : Primrec (fun x : ctx=>x.2.unpair) := Primrec.unpair.comp hj
  have huv : Primrec (fun x : ctx=>x.2.unpair.1.unpair) :=
    Primrec.unpair.comp (Primrec.fst.comp huvp)
  have hpos : PrimrecPred (fun x : ctx=>0<x.2.unpair.1.unpair.1) :=
    Primrec.nat_lt.comp (Primrec.const 0) (Primrec.fst.comp huv)
  have hproper : PrimrecPred (fun x : ctx=>x.2.unpair.1.unpair.1<x.2.unpair.1.unpair.2) :=
    Primrec.nat_lt.comp (Primrec.fst.comp huv) (Primrec.snd.comp huv)
  have hlt : PrimrecPred (fun x : ctx=>x.1.1*x.2.unpair.1.unpair.2<
      x.2.unpair.1.unpair.1*x.1.2) :=
    Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.fst.comp had) (Primrec.snd.comp huv))
      (Primrec.nat_mul.comp (Primrec.fst.comp huv) (Primrec.snd.comp had))
  have hmatch : PrimrecPred (fun x : ctx=>probeSearch c m x.2.unpair.1.unpair x.2.unpair.2=some 0) :=
    Primrec.eq.comp ((probeSearch_prim c m).comp huv (Primrec.snd.comp huvp)) (Primrec.const _)
  exact Primrec.ite (hpos.and (hproper.and (hlt.and hmatch))) (Primrec.const _) (Primrec.const _)

theorem semanticLargerSearch_dom (c : Nat.Partrec.Code) (m : Nat) (a d : Nat) :
    (Nat.rfindOpt (semanticLargerSearch c m (a,d))).Dom ↔
      ∃ u v : Nat,0<u ∧ u<v ∧ a*v<u*d ∧
        ∃ n,godelFull (universalClose (guardedNativeGrant u v m))∈c.eval n := by
  rw [Nat.rfindOpt_dom]
  constructor
  · rintro ⟨j,w,hw⟩
    unfold semanticLargerSearch at hw
    dsimp only at hw
    split at hw
    · rename_i h
      refine ⟨_,_,h.1,h.2.1,h.2.2.1,?_⟩
      apply (probeSearch_dom c m _).mp
      exact Nat.rfindOpt_dom.mpr ⟨j.unpair.2,0,by rw [h.2.2.2];simp⟩
    · simp at hw
  · rintro ⟨u,v,hu,huv,hlt,h⟩
    obtain ⟨j,w,hw⟩ := Nat.rfindOpt_dom.mp ((probeSearch_dom c m (u,v)).mpr h)
    have hs : probeSearch c m (u,v) j=some 0 := by
      unfold probeSearch at hw ⊢
      split at hw
      · rename_i he; simp [he]
      · simp at hw
    refine ⟨Nat.pair (Nat.pair u v) j,0,?_⟩
    simp [semanticLargerSearch,Nat.unpair_pair,hu,huv,hlt,hs]

/-- Recover the strict first rational cut from a c.e. listing of actual
    SEMANTIC closed consequences. Searching for a strictly larger proved
    probe avoids any assumption about the semantic equality boundary. -/
theorem semanticMixed_enumeration_first_cut (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t b : ℝ} (hs : 0<s) (hs1 : s≤1) (hb : b≤s)
    (h : GodelEnumerable (semanticClosed (closedTwoPrime p q s t b))) :
    CEParetoCut s := by
  obtain ⟨c,hc⟩ := h
  refine ⟨fun ad=>Nat.rfindOpt (semanticLargerSearch c p ad),
    Partrec.rfindOpt (semanticLargerSearch_prim c p).to_comp,?_⟩
  intro a d ha had
  have hd : 0<d := ha.trans had
  change (Nat.rfindOpt (semanticLargerSearch c p (a,d))).Dom ↔ rate a d<s
  rw [semanticLargerSearch_dom]
  constructor
  · rintro ⟨u,v,hu,huv,hlt,hprobe⟩
    have hv : 0<v := hu.trans huv
    by_contra! hbad
    have hstrict := hbad.trans_lt ((rate_lt_iff hd hv).mpr hlt)
    obtain ⟨G,hG,n,ss,hnot⟩ := twoPrime_semantic_omit_first p q hpq (t:=t) hs hb hu hv huv hstrict
    exact hnot (((hc _).mpr hprobe).2 (hull G) hG n ss)
  · intro h
    obtain ⟨u,v,hu,hv,huv,hlo,hhi⟩ := exists_rate_between (rate_pos ha hd).le h hs1
    have hax : closedTwoPrime p q s t b (universalClose (guardedNativeGrant u v p)) :=
      ⟨_,Or.inr (Or.inl ⟨u,v,0,hu,hv,huv,hhi,by simp only [Nat.zero_add,pow_one]⟩),rfl⟩
    refine ⟨u,v,hu,huv,(rate_lt_iff hd hv).mp hlo,(hc _).mp ?_⟩
    exact ⟨universalClose_closed _,fun M hm n ss=>hm _ hax n ss⟩

theorem semanticMixed_enumeration_recovers_cuts (p q : Nat) [Fact p.Prime] [Fact q.Prime] (hpq : p≠q)
    {s t b : ℝ} (hs : 0<s) (ht : 0<t) (hs1 : s≤1) (ht1 : t≤1) (hbs : b≤s) (hbt : b≤t)
    (h : GodelEnumerable (semanticClosed (closedTwoPrime p q s t b))) :
    CEParetoCut s ∧ CEParetoCut t := by
  refine ⟨semanticMixed_enumeration_first_cut p q hpq hs hs1 hbs h,?_⟩
  have hswap : closedTwoPrime p q s t b=closedTwoPrime q p t s b := by
    funext z
    apply propext
    constructor <;> rintro ⟨w,hw,rfl⟩
    · exact ⟨w,(twoPrimeCut_swap p q s t b _).mp hw,rfl⟩
    · exact ⟨w,(twoPrimeCut_swap p q s t b _).mpr hw,rfl⟩
  rw [hswap] at h
  exact semanticMixed_enumeration_first_cut q p (Ne.symm hpq) ht ht1 hbt h

#print axioms semanticLargerSearch_prim
#print axioms semanticLargerSearch_dom
#print axioms semanticMixed_enumeration_first_cut
#print axioms semanticMixed_enumeration_recovers_cuts
end
end ATG.GuardedResourcePrograms
