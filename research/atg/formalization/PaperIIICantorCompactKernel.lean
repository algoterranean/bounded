import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Computability.PartrecCode
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.Compact
set_option maxHeartbeats 3000000
set_option linter.unusedSimpArgs false
set_option linter.unnecessarySeqFocus false
namespace ATGPaperIIICantorCompactKernel
open Set Filter
open scoped Topology
noncomputable section
/- Independent kernel of the manuscript's isolated rational frontier family.
   Concrete geometric definitions agree with GuardedCantorFiber and
   GuardedCantorFiberNecessity; this module intentionally imports only
   Mathlib, not the full actual bounded-theory hierarchy.  It verifies
   the exact complementary-halting characterization of avoided boxes.
   The actual theorem-set transfer lives in GuardedCantorFiberSufficiency.
-/
abbrev ResourcePoint := ℝ×ℝ
def rate (a d : Nat) : ℝ := (a:ℝ)/d

theorem rate_le_iff {a d b e : Nat} (hd : 0<d) (he : 0<e) :
    rate a d≤rate b e ↔ a*e≤b*d := by
  unfold rate
  rw [div_le_div_iff₀ (by exact_mod_cast hd) (by exact_mod_cast he)]
  exact_mod_cast Iff.rfl

def frontierPoint (x : ℝ) : ResourcePoint := (1-x,x)
abbrev BoxCode := (Nat×Nat)×(Nat×Nat)
def boxX (r : BoxCode) : ℝ := rate r.1.1 r.1.2
def boxY (r : BoxCode) : ℝ := rate r.2.1 r.2.2
def validBox (r : BoxCode) : Prop :=
  0<r.1.1 ∧ r.1.1≤r.1.2 ∧ 0<r.2.1 ∧ r.2.1≤r.2.2
def properBox (r : BoxCode) : Prop :=
  0<r.1.1 ∧ r.1.1<r.1.2 ∧ 0<r.2.1 ∧ r.2.1<r.2.2

def closedLower (r : BoxCode) : Set ResourcePoint := {u|u.1≤boxX r ∧ u.2≤boxY r}
def openLower (r : BoxCode) : Set ResourcePoint := {u|u.1<boxX r ∧ u.2<boxY r}
def boxAvoid (A : Set ResourcePoint) (r : BoxCode) : Prop :=
  ∀ u∈A,boxX r<u.1 ∨ boxY r<u.2

def fracLE (u v : Nat×Nat) : Prop := u.1*v.2≤v.1*u.2

instance (u v : Nat×Nat) : Decidable (fracLE u v) := by
  unfold fracLE; infer_instance

theorem fracLE_iff (u v : Nat×Nat) (hu : 0<u.2) (hv : 0<v.2) :
    fracLE u v ↔ rate u.1 u.2≤rate v.1 v.2 := (rate_le_iff hu hv).symm

theorem validBox_den (r : BoxCode) (hr : validBox r) : 0<r.1.2 ∧ 0<r.2.2 :=
  ⟨hr.1.trans_le hr.2.1,hr.2.2.1.trans_le hr.2.2.2⟩

def CEBoxAvoid (A : Set ResourcePoint) : Prop :=
  ∃ f : BoxCode→.Nat,Partrec f ∧ ∀ r,validBox r→((f r).Dom ↔ boxAvoid A r)
def fiberIndex (n : Nat) : ℝ := 1/4 + (1/40:ℝ)/(n+1)

theorem fiberIndex_bounds (n : Nat) : (1/4:ℝ)<fiberIndex n ∧ fiberIndex n<3/10 := by
  have hpos : 0<(n:ℝ)+1 := by positivity
  have h₁ : 0<(1/40:ℝ)/(n+1) := div_pos (by norm_num) hpos
  have h₂ : (1/40:ℝ)/(n+1)≤1/40 := (div_le_iff₀ hpos).mpr (by
    have hn : 0≤(n:ℝ) := Nat.cast_nonneg n
    nlinarith)
  unfold fiberIndex
  exact ⟨by linarith,by linarith⟩

theorem fiberIndex_strictAnti : StrictAnti fiberIndex := by
  intro i j hij
  unfold fiberIndex
  have h : (i:ℝ)+1<(j:ℝ)+1 := by exact_mod_cast Nat.add_lt_add_right hij 1
  exact add_lt_add_right ((div_lt_div_iff_of_pos_left (by norm_num : (0:ℝ)<1/40) (by positivity) (by positivity)).mpr h) _

theorem fiberIndex_tendsto : Tendsto fiberIndex atTop (𝓝 (1/4:ℝ)) := by
  have h : Tendsto (fun n : Nat=>1/((n:ℝ)+1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have h' := (tendsto_const_nhds (x:=(1/40:ℝ))).mul h
  convert (tendsto_const_nhds (x:=(1/4:ℝ))).add h' using 1
  · funext n
    simp [fiberIndex,div_eq_mul_inv]
  · simp

def cantorFiber (S : Set Nat) : Set ResourcePoint :=
  {frontierPoint (1/4),frontierPoint (3/10)} ∪ frontierPoint '' (fiberIndex '' S)

theorem cantorFiber_endpoint_lo (S : Set Nat) : frontierPoint (1/4)∈cantorFiber S := by simp [cantorFiber]
theorem cantorFiber_endpoint_hi (S : Set Nat) : frontierPoint (3/10)∈cantorFiber S := by simp [cantorFiber]
theorem cantorFiber_point (S : Set Nat) (n : Nat) :
    frontierPoint (fiberIndex n)∈cantorFiber S ↔ n∈S := by
  constructor
  · rintro (h|h)
    · have hh := fiberIndex_bounds n
      simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
      rcases h with h|h
      · have he : fiberIndex n=(1/4:ℝ):=congrArg Prod.snd h
        linarith
      · have he : fiberIndex n=(3/10:ℝ):=congrArg Prod.snd h
        linarith
    · obtain ⟨x,⟨j,hj,rfl⟩,he⟩:=h
      have hval : fiberIndex j=fiberIndex n := congrArg Prod.snd he
      exact (fiberIndex_strictAnti.injective hval) ▸ hj
  · intro h
    exact Or.inr ⟨_,⟨n,h,rfl⟩,rfl⟩

def CEAbsent (S : Set Nat) : Prop :=
  ∃ f : Nat→.Nat,Partrec f ∧ ∀ n,(f n).Dom↔n∉S

def indexRat (n : Nat) : Nat×Nat := (10*(n+1)+1,40*(n+1))
def indexBox (n : Nat) : BoxCode :=
  let r:=indexRat n
  ((r.2-r.1,r.2),r)

theorem indexRat_valid (n : Nat) : 0<(indexRat n).1 ∧ (indexRat n).1<(indexRat n).2 := by
  simp [indexRat];omega
theorem indexBox_valid (n : Nat) : validBox (indexBox n) := by
  have h:=indexRat_valid n
  simp [indexBox,validBox,h.1,h.2.le]
  omega

theorem indexRat_value (n : Nat) : rate (indexRat n).1 (indexRat n).2=fiberIndex n := by
  have hn : (n:ℝ)+1≠0 := by positivity
  simp only [indexRat,rate,fiberIndex,Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one]
  field_simp
  <;> ring

theorem indexBox_Y (n : Nat) : boxY (indexBox n)=fiberIndex n :=
  indexRat_value n

theorem indexBox_X (n : Nat) : boxX (indexBox n)=1-fiberIndex n := by
  have h:=indexRat_valid n
  rw [←indexRat_value n]
  unfold indexBox boxX rate
  rw [Nat.cast_sub h.2.le]
  rw [sub_div,div_self]
  exact_mod_cast ne_of_gt (h.1.trans h.2)

theorem indexRat_prim : Primrec indexRat :=
  (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 10) Primrec.succ)).pair
    (Primrec.nat_mul.comp (Primrec.const 40) Primrec.succ)
theorem indexBox_prim : Primrec indexBox := by
  have ha:=Primrec.fst.comp indexRat_prim
  have hd:=Primrec.snd.comp indexRat_prim
  exact ((Primrec.nat_sub.comp hd ha).pair hd).pair indexRat_prim

def fracLT (u v : Nat×Nat) : Prop := u.1*v.2<v.1*u.2
instance (u v : Nat×Nat) : Decidable (fracLT u v) := by unfold fracLT; infer_instance

theorem fracLT_iff (u v : Nat×Nat) (hu : 0<u.2) (hv : 0<v.2) :
    fracLT u v ↔ rate u.1 u.2<rate v.1 v.2 := by
  simpa [fracLT,fracLE,not_le] using not_congr (fracLE_iff v u hv hu)

theorem fracLT_prim : PrimrecRel fracLT :=
  Primrec.nat_lt.comp (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.fst) (Primrec.snd.comp Primrec.snd))
    (Primrec.nat_mul.comp (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.fst))

def compFrac (u : Nat×Nat) : Nat×Nat := (u.2-u.1,u.2)

theorem compFrac_prim : Primrec compFrac :=
  (Primrec.nat_sub.comp Primrec.snd Primrec.fst).pair Primrec.snd

theorem compFrac_rate (u : Nat×Nat) (hu : 0<u.2) (hle : u.1≤u.2) :
    rate (compFrac u).1 (compFrac u).2=1-rate u.1 u.2 := by
  unfold compFrac rate
  rw [Nat.cast_sub hle,sub_div,div_self]
  exact_mod_cast hu.ne'

def pointBoxAvoid (r : BoxCode) (u : Nat×Nat) : Prop :=
  fracLT r.1 (compFrac u) ∨ fracLT r.2 u
instance (r : BoxCode) (u : Nat×Nat) : Decidable (pointBoxAvoid r u) := by unfold pointBoxAvoid; infer_instance

theorem pointBoxAvoid_iff (r : BoxCode) (hr : validBox r) (u : Nat×Nat)
    (hu : 0<u.2) (hle:u.1≤u.2) :
    pointBoxAvoid r u ↔ boxX r<(frontierPoint (rate u.1 u.2)).1 ∨ boxY r<(frontierPoint (rate u.1 u.2)).2 := by
  have hd:=validBox_den r hr
  unfold pointBoxAvoid boxX boxY frontierPoint
  dsimp
  rw [fracLT_iff r.1 (compFrac u) hd.1 hu,fracLT_iff r.2 u hd.2 hu,compFrac_rate u hu hle]

theorem pointBoxAvoid_prim : PrimrecRel pointBoxAvoid :=
  (fracLT_prim.comp (Primrec.fst.comp Primrec.fst) (compFrac_prim.comp Primrec.snd)).or
    (fracLT_prim.comp (Primrec.snd.comp Primrec.fst) Primrec.snd)

def fiberTailAvoid (r : BoxCode) (N : Nat) : Prop :=
  fracLT r.1 (compFrac (indexRat N)) ∨ fracLT r.2 (1,4)
instance (r : BoxCode) (N : Nat) : Decidable (fiberTailAvoid r N) := by unfold fiberTailAvoid; infer_instance

theorem fiberTailAvoid_iff (r : BoxCode) (hr : validBox r) (N : Nat) :
    fiberTailAvoid r N ↔ boxX r<1-fiberIndex N ∨ boxY r<1/4 := by
  have h:=indexRat_valid N
  have hd:=validBox_den r hr
  unfold fiberTailAvoid boxX boxY
  rw [fracLT_iff r.1 (compFrac (indexRat N)) hd.1 (h.1.trans h.2),fracLT_iff r.2 (1,4) hd.2 (by decide : 0<(1,4).2),
    compFrac_rate _ (h.1.trans h.2) h.2.le,indexRat_value]
  norm_num [rate]

theorem fiberTailAvoid_prim : PrimrecRel fiberTailAvoid :=
  (fracLT_prim.comp (Primrec.fst.comp Primrec.fst) (compFrac_prim.comp (indexRat_prim.comp Primrec.snd))).or
    (fracLT_prim.comp (Primrec.snd.comp Primrec.fst) (Primrec.const (1,4)))

theorem fiberIndex_pointAvoid_iff (r : BoxCode) (hr : validBox r) (n : Nat) :
    pointBoxAvoid r (indexRat n) ↔ boxX r<1-fiberIndex n ∨ boxY r<fiberIndex n := by
  have h:=indexRat_valid n
  rw [pointBoxAvoid_iff r hr _ (h.1.trans h.2) h.2.le,indexRat_value]
  rfl

theorem fiberTailAvoid_sound (r : BoxCode) (hr : validBox r) (N n : Nat) (hN : N≤n)
    (h : fiberTailAvoid r N) : pointBoxAvoid r (indexRat n) := by
  rw [fiberTailAvoid_iff r hr N] at h
  rw [fiberIndex_pointAvoid_iff r hr n]
  rcases h with h|h
  · exact Or.inl (lt_of_lt_of_le h (by linarith [fiberIndex_strictAnti.antitone hN]))
  · exact Or.inr (h.trans (fiberIndex_bounds n).1)

theorem fiberTailAvoid_exists (r : BoxCode) (hr : validBox r)
    (hlo : pointBoxAvoid r (1,4)) : ∃ N,fiberTailAvoid r N := by
  have h : boxX r<3/4 ∨ boxY r<1/4 := by
    have hh:=(pointBoxAvoid_iff r hr (1,4) (by decide) (by decide)).mp hlo
    norm_num [frontierPoint,rate] at hh
    exact hh
  rcases h with h|h
  · obtain ⟨N,hN⟩:=exists_nat_gt ((1/40:ℝ)/(3/4-boxX r))
    have hpos : 0<3/4-boxX r := by linarith
    have hm:= (div_lt_iff₀ hpos).mp hN
    have hposN : 0<(N:ℝ)+1 := by positivity
    have hh : (1/40:ℝ)/((N:ℝ)+1)<3/4-boxX r :=
      (div_lt_iff₀ hposN).mpr (by nlinarith)
    exact ⟨N,(fiberTailAvoid_iff r hr N).mpr (Or.inl (by unfold fiberIndex; linarith))⟩
  · exact ⟨0,(fiberTailAvoid_iff r hr 0).mpr (Or.inr h)⟩

theorem cantorFiber_avoid_exact (S : Set Nat) (r : BoxCode) (hr : validBox r) :
    boxAvoid (cantorFiber S) r ↔
    pointBoxAvoid r (1,4) ∧ pointBoxAvoid r (3,10) ∧
      ∃ N,fiberTailAvoid r N ∧ ∀ n<N,pointBoxAvoid r (indexRat n) ∨ n∉S := by
  constructor
  · intro h
    have hlo : pointBoxAvoid r (1,4) := (pointBoxAvoid_iff r hr _ (by decide) (by decide)).mpr
      (by simpa [rate] using h _ (cantorFiber_endpoint_lo S))
    have hhi : pointBoxAvoid r (3,10) := (pointBoxAvoid_iff r hr _ (by decide) (by decide)).mpr
      (by simpa [rate] using h _ (cantorFiber_endpoint_hi S))
    obtain ⟨N,hN⟩:=fiberTailAvoid_exists r hr hlo
    refine ⟨hlo,hhi,N,hN,?_⟩
    intro n hn
    by_cases hs:n∈S
    · exact Or.inl ((fiberIndex_pointAvoid_iff r hr n).mpr
        (by simpa [frontierPoint] using h _ ((cantorFiber_point S n).mpr hs)))
    · exact Or.inr hs
  · rintro ⟨hlo,hhi,N,hN,hsmall⟩ u hu
    rcases hu with h|⟨x,⟨n,hn,rfl⟩,rfl⟩
    · simp at h
      rcases h with rfl|rfl
      · simpa [rate] using (pointBoxAvoid_iff r hr (1,4) (by decide) (by decide)).mp hlo
      · simpa [rate] using (pointBoxAvoid_iff r hr (3,10) (by decide) (by decide)).mp hhi
    · have hpoint : pointBoxAvoid r (indexRat n) := by
        by_cases h:n<N
        · exact (hsmall n h).resolve_right (by simpa using hn)
        · exact fiberTailAvoid_sound r hr N n (by omega) hN
      simpa [frontierPoint] using (fiberIndex_pointAvoid_iff r hr n).mp hpoint


/-- A bounded certificate of all small exceptional coordinates.  Each
    missing selected point is witnessed by a genuine bounded halting
    computation of the complement semidecider. -/
def fiberPrefixCert (c : Nat.Partrec.Code) (n : Nat) (y : BoxCode×Nat) : Prop :=
  pointBoxAvoid y.1 (indexRat n) ∨ (Nat.Partrec.Code.evaln y.2 c n).isSome

instance (c : Nat.Partrec.Code) (n : Nat) (y : BoxCode×Nat) : Decidable (fiberPrefixCert c n y) := by
  unfold fiberPrefixCert
  infer_instance

theorem fiberPrefixCert_prim (c : Nat.Partrec.Code) : PrimrecRel (fiberPrefixCert c) := by
  have hr := Primrec.fst.comp (Primrec.snd : Primrec (@Prod.snd Nat (BoxCode×Nat)))
  have hk := Primrec.snd.comp (Primrec.snd : Primrec (@Prod.snd Nat (BoxCode×Nat)))
  have hn : Primrec (@Prod.fst Nat (BoxCode×Nat)) := Primrec.fst
  have he:=Nat.Partrec.Code.primrec_evaln.comp ((hk.pair (Primrec.const c)).pair hn)
  have he' : PrimrecPred (fun x : Nat×(BoxCode×Nat)=>(Nat.Partrec.Code.evaln x.2.2 c x.1).isSome) :=
    Primrec.primrecPred ((Primrec.option_isSome.comp he).of_eq (fun _=>by simp))
  exact (pointBoxAvoid_prim.comp hr (indexRat_prim.comp hn)).or he'

def fiberSearchTest (c : Nat.Partrec.Code) (r : BoxCode) (j : Nat) : Prop :=
  pointBoxAvoid r (1,4) ∧ pointBoxAvoid r (3,10) ∧ fiberTailAvoid r j.unpair.1 ∧
    ∀ n∈List.range j.unpair.1,fiberPrefixCert c n (r,j.unpair.2)

instance (c : Nat.Partrec.Code) (r : BoxCode) (j : Nat) : Decidable (fiberSearchTest c r j) := by
  unfold fiberSearchTest
  infer_instance

def fiberSearch (c : Nat.Partrec.Code) (r : BoxCode) (j : Nat) : Option Nat :=
  if fiberSearchTest c r j then some 0 else none

theorem fiberSearchTest_prim (c : Nat.Partrec.Code) : PrimrecRel (fiberSearchTest c) := by
  have hr : Primrec (@Prod.fst BoxCode Nat) := Primrec.fst
  have hp := pointBoxAvoid_prim.comp hr (Primrec.const (1,4))
  have hq := pointBoxAvoid_prim.comp hr (Primrec.const (3,10))
  have hN := Primrec.fst.comp (Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd BoxCode Nat)))
  have hK := Primrec.snd.comp (Primrec.unpair.comp (Primrec.snd : Primrec (@Prod.snd BoxCode Nat)))
  have ht := fiberTailAvoid_prim.comp hr hN
  have hh := (fiberPrefixCert_prim c).forall_mem_list.comp (Primrec.list_range.comp hN) (hr.pair hK)
  exact hp.and (hq.and (ht.and hh))

theorem fiberSearch_prim (c : Nat.Partrec.Code) : Primrec₂ (fiberSearch c) :=
  Primrec.ite (fiberSearchTest_prim c) (Primrec.const (some 0)) (Primrec.const none)

theorem CEAbsent_code (S : Set Nat) (h : CEAbsent S) :
    ∃ c : Nat.Partrec.Code,∀ n, (∃ k,(Nat.Partrec.Code.evaln k c n).isSome) ↔ n∉S := by
  obtain ⟨f,hf,hs⟩:=h
  obtain ⟨c,hc⟩:=Nat.Partrec.Code.exists_code.mp (Partrec.nat_iff.mp hf)
  refine ⟨c,fun n=>?_⟩
  rw [←hs n]
  constructor
  · rintro ⟨k,hk⟩
    obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp hk
    have hh : v∈c.eval n := Nat.Partrec.Code.evaln_complete.mpr ⟨k,by simp [hv]⟩
    rw [hc] at hh
    exact hh.1
  · intro hh
    have hv : (f n).get hh∈c.eval n := by rw [hc];exact Part.get_mem hh
    obtain ⟨k,hk⟩:=Nat.Partrec.Code.evaln_complete.mp hv
    exact ⟨k,Option.isSome_iff_exists.mpr ⟨_,hk⟩⟩

theorem fiberPrefixCert_mono (c : Nat.Partrec.Code) (r : BoxCode) (n k l : Nat) (hkl:k≤l)
    (h : fiberPrefixCert c n (r,k)) : fiberPrefixCert c n (r,l) := by
  rcases h with h|h
  · exact Or.inl h
  · obtain ⟨v,hv⟩:=Option.isSome_iff_exists.mp h
    exact Or.inr (Option.isSome_iff_exists.mpr ⟨v,Nat.Partrec.Code.evaln_mono hkl (by exact hv)⟩)

theorem fiberPrefixCert_exists (S : Set Nat) (c : Nat.Partrec.Code)
    (hc : ∀ n, (∃ k,(Nat.Partrec.Code.evaln k c n).isSome) ↔ n∉S)
    (r : BoxCode) (N : Nat)
    (h : ∀ n<N,pointBoxAvoid r (indexRat n) ∨ n∉S) :
    ∃ K,∀ n<N,fiberPrefixCert c n (r,K) := by
  induction N with
  | zero => exact ⟨0,by simp⟩
  | succ N ih =>
    obtain ⟨K,hK⟩:=ih (fun n hn=>h n (by omega))
    have ha : ∃ k,fiberPrefixCert c N (r,k) := by
      rcases h N (by omega) with hh|hh
      · exact ⟨0,Or.inl hh⟩
      · obtain ⟨k,hk⟩:=(hc N).mpr hh
        exact ⟨k,Or.inr hk⟩
    obtain ⟨k,hk⟩:=ha
    refine ⟨max K k,fun n hn=>?_⟩
    by_cases hlt:n<N
    · exact fiberPrefixCert_mono c r n K _ (le_max_left ..) (hK n hlt)
    · have he : n=N := by omega
      subst n
      exact fiberPrefixCert_mono c r N k _ (le_max_right ..) hk

theorem fiberSearch_dom (S : Set Nat) (c : Nat.Partrec.Code)
    (hc : ∀ n, (∃ k,(Nat.Partrec.Code.evaln k c n).isSome) ↔ n∉S)
    (r : BoxCode) (hr : validBox r) :
    (Nat.rfindOpt (fiberSearch c r)).Dom ↔ boxAvoid (cantorFiber S) r := by
  rw [Nat.rfindOpt_dom,cantorFiber_avoid_exact S r hr]
  constructor
  · rintro ⟨j,v,hv⟩
    unfold fiberSearch at hv
    split at hv
    · rename_i ht
      refine ⟨ht.1,ht.2.1,j.unpair.1,ht.2.2.1,fun n hn=>?_⟩
      rcases ht.2.2.2 n (List.mem_range.mpr hn) with h|h
      · exact Or.inl h
      · exact Or.inr ((hc n).mp ⟨j.unpair.2,h⟩)
    · simp at hv
  · rintro ⟨hl,hh,N,hN,hs⟩
    obtain ⟨K,hK⟩:=fiberPrefixCert_exists S c hc r N hs
    have ht : fiberSearchTest c r (Nat.pair N K) := by
      simpa [fiberSearchTest,Nat.unpair_pair,List.mem_range] using And.intro hl (And.intro hh (And.intro hN hK))
    exact ⟨Nat.pair N K,0,by simp [fiberSearch,ht]⟩

theorem CEAbsent_implies_cantorFiber_boxes (S : Set Nat) (h : CEAbsent S) :
    CEBoxAvoid (cantorFiber S) := by
  obtain ⟨c,hc⟩:=CEAbsent_code S h
  exact ⟨fun r=>Nat.rfindOpt (fiberSearch c r),Partrec.rfindOpt (fiberSearch_prim c).to_comp,
    fun r hr=>fiberSearch_dom S c hc r hr⟩

theorem cantorFiber_minima (S : Set Nat) (u : ResourcePoint) (hu : u∈cantorFiber S) :
    (7/10:ℝ)≤u.1 ∧ (1/4:ℝ)≤u.2 := by
  rcases hu with h|⟨x,⟨n,hn,rfl⟩,rfl⟩
  · simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl|rfl <;> norm_num [frontierPoint]
  · have h:=fiberIndex_bounds n
    dsimp [frontierPoint]
    constructor <;> linarith


theorem cantorFiber_frontier (S : Set Nat) (u : ResourcePoint) (hu : u∈cantorFiber S) :
    ∃ x,u=frontierPoint x := by
  rcases hu with h|⟨x,hx,rfl⟩
  · rcases List.mem_cons.mp (show u∈[frontierPoint (1/4),frontierPoint (3/10)] by simpa using h) with rfl|h
    · exact ⟨1/4,rfl⟩
    · have he : u=frontierPoint (3/10) := by simpa using h
      exact ⟨3/10,he⟩
  · exact ⟨x,rfl⟩

/-- A singleton rational lower box on the frontier meets the compact
family exactly at the isolated selected coordinate. -/
theorem indexBox_avoid_iff (S : Set Nat) (n : Nat) :
    boxAvoid (cantorFiber S) (indexBox n) ↔ n∉S := by
  constructor
  · intro h hn
    have hbad:=h (frontierPoint (fiberIndex n)) ((cantorFiber_point S n).mpr hn)
    rw [indexBox_X,indexBox_Y] at hbad
    simpa [frontierPoint] using hbad
  · intro h u hu
    obtain ⟨x,rfl⟩:=cantorFiber_frontier S u hu
    rw [indexBox_X,indexBox_Y]
    unfold frontierPoint
    dsimp
    by_contra! hbad
    have he : x=fiberIndex n := by linarith [hbad.1,hbad.2]
    subst x
    exact h ((cantorFiber_point S n).mp hu)

theorem cantorFiber_boxes_imply_CEAbsent (S : Set Nat) (h : CEBoxAvoid (cantorFiber S)) :
    CEAbsent S := by
  obtain ⟨f,hf,he⟩:=h
  exact ⟨fun n=>f (indexBox n),hf.comp indexBox_prim.to_comp,
    fun n=>(he _ (indexBox_valid n)).trans (indexBox_avoid_iff S n)⟩


/-- Exact computability criterion of the concrete compact frontier family. -/
theorem cantorFiber_box_effectivity (S : Set Nat) : CEBoxAvoid (cantorFiber S) ↔ CEAbsent S :=
  ⟨cantorFiber_boxes_imply_CEAbsent S,CEAbsent_implies_cantorFiber_boxes S⟩

#print axioms rate_le_iff
#print axioms fracLE_iff
#print axioms validBox_den
#print axioms fiberIndex_bounds
#print axioms fiberIndex_strictAnti
#print axioms fiberIndex_tendsto
#print axioms cantorFiber_endpoint_lo
#print axioms cantorFiber_endpoint_hi
#print axioms cantorFiber_point
#print axioms indexRat_valid
#print axioms indexBox_valid
#print axioms indexRat_value
#print axioms indexBox_Y
#print axioms indexBox_X
#print axioms indexRat_prim
#print axioms indexBox_prim
#print axioms fracLT_iff
#print axioms fracLT_prim
#print axioms compFrac_prim
#print axioms compFrac_rate
#print axioms pointBoxAvoid_iff
#print axioms pointBoxAvoid_prim
#print axioms fiberTailAvoid_iff
#print axioms fiberTailAvoid_prim
#print axioms fiberIndex_pointAvoid_iff
#print axioms fiberTailAvoid_sound
#print axioms fiberTailAvoid_exists
#print axioms cantorFiber_avoid_exact
#print axioms fiberPrefixCert_prim
#print axioms fiberSearchTest_prim
#print axioms fiberSearch_prim
#print axioms CEAbsent_code
#print axioms fiberPrefixCert_mono
#print axioms fiberPrefixCert_exists
#print axioms fiberSearch_dom
#print axioms CEAbsent_implies_cantorFiber_boxes
#print axioms cantorFiber_minima
#print axioms cantorFiber_frontier
#print axioms indexBox_avoid_iff
#print axioms cantorFiber_boxes_imply_CEAbsent
#print axioms cantorFiber_box_effectivity
end
end ATGPaperIIICantorCompactKernel
