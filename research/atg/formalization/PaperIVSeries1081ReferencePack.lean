import PaperIVSeries1081ReferenceSound

namespace ATG.PaperIVSeries1081
open ATG.PaperIVSeries1080 ATG.PaperIVSeries1079 ATG.PaperIVSeries1078 ATG.PaperIVSeries1077
open ATG.TwoSorted PaperI.NativeFormula PaperI.Native
set_option maxHeartbeats 2500000

abbrev succeeds (n j : Nat) : Prop :=
  ultraExceeds (ultraDen j) (2*(n+1)*ultraDen j)=true

theorem some_success (n : Nat) : ∃ j, succeeds n j :=
  ⟨Nat.size (n+1)+1,ultra_comparator_eventually_passes n⟩

noncomputable def firstPass (n : Nat) : Nat := Nat.find (some_success n)

theorem first_pass_true (n : Nat) : succeeds n (firstPass n) :=
  Nat.find_spec (some_success n)

theorem before_pass_false (n i : Nat) (hi : i<firstPass n) :
    passed n (stageRow n (ultraNum i) (ultraDen i))=false := by
  have h := Nat.find_min (some_success n) hi
  apply Bool.eq_false_iff.mpr
  intro ht
  exact h ((stage_pass_exact n _ _).mp ht)

theorem first_pass_bound (n : Nat) : firstPass n≤n+2 := by
  have hsize : Nat.size (n+1)≤n+1 :=
    Nat.size_le.mpr (Nat.lt_pow_self (by decide : 1<2))
  have hj : firstPass n≤Nat.size (n+1)+1 :=
    Nat.find_min' (some_success n) (ultra_comparator_eventually_passes n)
  omega

theorem first_pass_den_bound (n i : Nat) (hi : i≤firstPass n) :
    ultraDen i≤pairBound n := by
  cases i with
  | zero => change 10≤4*(n+1)^2+10; omega
  | succ i =>
      exact le_trans (failed_next_den_bound n i (before_pass_false n i (by omega)))
        (Nat.le_add_right _ _)

/-- The exact polynomially bounded rectangular standard witness values.
Each non-pair tag stores a genuine sequential clipped power. This is a
mathematical finite constructor; using uncapped exponents to define its
values is not an asserted binary-time evaluation algorithm. -/
def refValue (n i tag : Nat) : Nat :=
  if tag=0 then ultraNum i
  else if tag=1 then ultraDen i
  else if tag=2 then min (cap n (ultraDen i)) (10^(ultraDen i))
  else if tag=3 then min (cap n (ultraDen i)) (10^(10^(ultraDen i)))
  else min (cap n (ultraDen i)) (10^(tag-4))

theorem refValue_bound (n i tag : Nat) (hi : i≤firstPass n) :
    refValue n i tag≤B n := by
  have hq := first_pass_den_bound n i hi
  have hc : cap n (ultraDen i)≤B n := by
    unfold cap B capBound
    exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hq) _
  have hq' : ultraDen i≤B n := by
    unfold B capBound
    have hpos : 1≤2*(n+1) := by omega
    exact le_trans hq (by nlinarith)
  unfold refValue
  split; · exact le_trans (num_lt_den i).le hq'
  split; · exact hq'
  split; · exact le_trans (min_le_left _ _) hc
  split <;> exact le_trans (min_le_left _ _) hc

def packRef (n t : Nat) : List Bool :=
  mark (List.ofFn fun a : Fin (area n t)=>
    let row := a.val/(B n+1)
    let v := a.val%(B n+1)
    let i := row/(B n+5)
    let k := row%(B n+5)
    v==refValue n i k)

theorem rect_addr_lt (n t i tag v : Nat) (hi:i≤t) (ht:tag≤B n+4) (hv:v≤B n) :
    addr n i tag v<area n t := by
  have hrow : i*(B n+5)+tag < (t+1)*(B n+5) := by
    have h := Nat.mul_le_mul_right (B n+5) (by omega : i+1≤t+1)
    rw [Nat.add_mul,one_mul] at h
    omega
  have hh := Nat.mul_le_mul_right (B n+1)
    (show i*(B n+5)+tag+1≤(t+1)*(B n+5) by omega)
  rw [Nat.add_mul,one_mul] at hh
  unfold addr area
  omega

theorem row_divmod (a m v : Nat) (hm : 0<m) (hv : v<m) :
    (a*m+v)/m=a ∧ (a*m+v)%m=v := by
  rw [mul_comm a m,add_comm]
  constructor
  · rw [Nat.add_mul_div_left _ _ hm,Nat.div_eq_of_lt hv,zero_add]
  · rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hv]

theorem packRef_length (n t : Nat) : (packRef n t).length=area n t+1 := by
  unfold packRef mark
  rw [List.length_append,List.length_ofFn]
  rfl

theorem packRef_read (n t i tag v : Nat) (hi:i≤t) (ht:tag≤B n+4) (hv:v≤B n) :
    read n i tag v (packRef n t)↔v=refValue n i tag := by
  have haddr := rect_addr_lt n t i tag v hi ht hv
  obtain ⟨hd,hm⟩ := row_divmod (i*(B n+5)+tag) (B n+1) v (by omega) (by omega)
  obtain ⟨hd',hm'⟩ := row_divmod i (B n+5) tag (by omega) (by omega)
  unfold ATG.PaperIVSeries1080.read bitAt packRef
  rw [mark,List.getD_eq_getElem?_getD,List.getElem?_append_left (by rw [List.length_ofFn];exact haddr),List.getElem?_ofFn]
  simp only [haddr,if_true,Option.getD_some]
  change ((addr n i tag v)%(B n+1)==refValue n ((addr n i tag v)/(B n+1)/(B n+5)) ((addr n i tag v)/(B n+1)%(B n+5)))=true↔_
  rw [addr,hd,hm,hd',hm']
  simp

theorem refValue_p (n i : Nat) : refValue n i 0=ultraNum i := by simp [refValue]
theorem refValue_q (n i : Nat) : refValue n i 1=ultraDen i := by simp [refValue]
theorem refValue_x (n i : Nat) : refValue n i 2=min (cap n (ultraDen i)) (10^(ultraDen i)) := by simp [refValue]
theorem refValue_y (n i : Nat) : refValue n i 3=min (cap n (ultraDen i)) (10^(10^(ultraDen i))) := by simp [refValue]
theorem refValue_pow (n i k : Nat) :
    refValue n i (4+k)=min (cap n (ultraDen i)) (10^k) := by
  have h0 : 4+k≠0 := by omega
  have h1 : 4+k≠1 := by omega
  have h2 : 4+k≠2 := by omega
  have h3 : 4+k≠3 := by omega
  simp [refValue,h0,h1,h2,h3,show 4+k-4=k by omega]

/-- A complete actual marked reference word exists for every represented
unary index, with precisely the executable output. -/
theorem packRef_valid (n : Nat) :
    RefLocal n (firstPass n) (checkerBit n) (packRef n (firstPass n)) := by
  let t:=firstPass n
  have hbit : checkerBit n≤1 := by
    rw [(checker_correct n).2]
    exact mechanical_bit ultraSchedule.slope ultraSchedule.slope_pos.le
      (ultraSchedule.slope_lt_one rfl rfl).le n
  have baseB : 10≤B n := by unfold B capBound pairBound; nlinarith
  have hinit : (packRef n t).length=area n t+1 := packRef_length n t
  have hmark : bitAt (packRef n t) (area n t) := by
    unfold packRef bitAt mark
    rw [List.getD_eq_getElem?_getD,List.getElem?_append_right (by rw [List.length_ofFn])]
    rw [List.length_ofFn,Nat.sub_self]
    rfl
  have hr (i tag v : Nat) (hi:i≤t) (ht:tag≤B n+4) (hv:v≤B n) :
      read n i tag v (packRef n t)↔v=refValue n i tag :=
    packRef_read n t i tag v hi ht hv
  refine ⟨hinit,hmark,first_pass_bound n,hbit,?_,?_,?_,?_⟩
  · apply (hr 0 0 1 (Nat.zero_le _) (by omega) (by omega)).mpr
    rfl
  · apply (hr 0 1 10 (Nat.zero_le _) (by omega) baseB).mpr
    rfl
  · intro i hi tag ht
    exact ⟨refValue n i tag,refValue_bound n i tag hi,fun u hu=>hr i tag u hi ht hu⟩
  · intro i hi p hp q hq x hx y hy hpR hqR hxR hyR
    have hpv := (hr i 0 p hi (by omega) hp).mp hpR
    have hqv := (hr i 1 q hi (by omega) hq).mp hqR
    have hxv := (hr i 2 x hi (by omega) hx).mp hxR
    have hyv := (hr i 3 y hi (by omega) hy).mp hyR
    rw [refValue_p] at hpv
    rw [refValue_q] at hqv
    rw [refValue_x] at hxv
    rw [refValue_y] at hyv
    subst p q
    have hC : cap n (ultraDen i)≤B n := by
      unfold cap B capBound
      exact Nat.add_le_add_right (Nat.mul_le_mul_left _ (first_pass_den_bound n i hi)) _
    have hCp : 1≤cap n (ultraDen i) := by unfold cap;omega
    refine ⟨ultra_den_pos i,(num_lt_den i).le,hC,?_,?_,?_,?_,?_,?_⟩
    · apply (hr i 4 1 hi (by omega) (by omega)).mpr
      rw [show 4=4+0 by rfl,refValue_pow,pow_zero,min_eq_right hCp]
    · exact (hr i (4+ultraDen i) x hi (by omega) hx).mpr (hxv.trans (refValue_pow _ _ _).symm)
    · apply (hr i (4+x) y hi (by omega) hy).mpr
      rw [refValue_pow,hxv,←capPow_exact _ 10 _,capPow_decimal_exp_cap]
      exact hyv
    · intro k hk u hu v hv hku hkv
      have hu' := (hr i (4+k) u hi (by omega) hu).mp hku
      have hv' := (hr i (4+(k+1)) v hi (by omega) hv).mp hkv
      rw [hu',hv',refValue_pow,refValue_pow,clipped_ten_step]
    · intro hit
      have hf := before_pass_false n i hit
      have hnext := stage_failed_schedule n i hf
      have hyQ : y=ultraDen (i+1) := by
        have hs := stage_failed_outer n (ultraNum i) (ultraDen i) hf
        have he := stage_outer_exact n (ultraNum i) (ultraDen i)
        rw [he] at hs
        exact hyv.trans hs
      have hpass : ¬ passed n (stageRow n (ultraNum i) (ultraDen i))=true := by rw [hf]; decide
      have hcomp : ¬ 2*(n+1)*ultraDen i<10^(10^ultraDen i) := fun hlt=>
        hpass ((stage_pass_exact _ _ _).mpr ((ultraExceeds_exact _ _).mpr hlt))
      have hylt : y<cap n (ultraDen i) := by rw [hyQ]; unfold cap; exact Nat.lt_succ_of_le (Nat.le_of_not_gt hcomp)
      refine ⟨hylt,(hr (i+1) 1 y (by omega) (by omega) hy).mpr (hyQ.trans (refValue_q _ _).symm),?_⟩
      let r:=10^(ultraExp (i+1)-ultraExp i)
      have hrEq : ultraDen i*r=y := by rw [hyQ,ultra_den_step]
      have hrb : r≤B n := by
        have hp := ultra_den_pos i
        exact le_trans (Nat.le_mul_of_pos_left r hp) (hrEq ▸ hy)
      have hnew : ultraNum i*r+1=ultraNum (i+1) := rfl
      have hnewb : ultraNum i*r+1≤B n := by rw [hnew]; exact refValue_bound n (i+1) 0 (by omega) |> (by simpa [refValue_p] using ·)
      exact ⟨r,hrb,hrEq,hnewb,(hr (i+1) 0 _ (by omega) (by omega) hnewb).mpr (hnew.trans (refValue_p _ _).symm)⟩
    · intro he
      subst i
      have hpass := first_pass_true n
      have hlt : 2*(n+1)*ultraDen t<10^(10^ultraDen t) := (ultraExceeds_exact _ _).mp hpass
      have hC' : cap n (ultraDen t)≤10^(10^ultraDen t) := by unfold cap;omega
      have hyC : y=cap n (ultraDen t) := hyv.trans (min_eq_left hC')
      let a:=((n+1)*ultraNum t)/ultraDen t
      let z:=(n*ultraNum t)/ultraDen t
      have hpB : ultraNum t≤B n := refValue_bound n t 0 (le_refl _) |> (by simpa [refValue_p] using ·)
      have hap : a≤(n+1)*B n := le_trans (Nat.div_le_self _ _) (Nat.mul_le_mul_left _ hpB)
      have hzp : z≤(n+1)*B n := le_trans (Nat.div_le_self _ _)
        (Nat.mul_le_mul (by omega) hpB)
      have hq0 := ultra_den_pos t
      have ha := (Nat.div_eq_iff hq0).mp (rfl : ((n+1)*ultraNum t)/ultraDen t=a)
      have hz := (Nat.div_eq_iff hq0).mp (rfl : (n*ultraNum t)/ultraDen t=z)
      have ha1 : ultraDen t*a≤(n+1)*ultraNum t := by simpa [mul_comm] using ha.1
      have hz1 : ultraDen t*z≤n*ultraNum t := by simpa [mul_comm] using hz.1
      have ha2 : (n+1)*ultraNum t<ultraDen t*(a+1) := by
        have hha : (n+1)*ultraNum t≤a*ultraDen t+ultraDen t-1 := ha.2
        rw [Nat.mul_add,mul_one,mul_comm (ultraDen t) a];omega
      have hz2 : n*ultraNum t<ultraDen t*(z+1) := by
        have hhz : n*ultraNum t≤z*ultraDen t+ultraDen t-1 := hz.2
        rw [Nat.mul_add,mul_one,mul_comm (ultraDen t) z];omega
      have hmono : z≤a := Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_succ n))
      have hword := ultra_checker_success t n hpass
      have hbval : checkerBit n=a-z := (checker_correct n).2.trans hword
      exact ⟨hyC,a,hap,z,hzp,ha1,ha2,⟨hz1,hz2⟩,by omega⟩

theorem reference_packed_complete (n : Nat) :
    Eval listModel (ATG.PaperIVSeries1080.numEnv n (firstPass n) (checkerBit n))
      (fun _=>packRef n (firstPass n)) referenceFormula :=
  (reference_formula_exact _ _ _ _).mpr (packRef_valid n)

theorem reference_packed_length (n : Nat) :
    (packRef n (firstPass n)).length≤(n+3)*(B n+5)*(B n+1)+1 := by
  have h := first_pass_bound n
  rw [packRef_length,area]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by omega))) _

end ATG.PaperIVSeries1081
