import PaperIIICNBareLaws

namespace ATGPaperIIICNBarePadding
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATGPaperIIIBitGuard ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent ATGPaperIIICNBare
open ATGPaperIIICNBarePow ATGPaperIIICNBareMask ATGPaperIIICNBarePPow ATGPaperIIICNBareRecords
open ATGPaperIIICNBareInverse ATGPaperIIICNBareAppend ATGPaperIIICNBareTotal ATGPaperIIICNBareLaws

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

theorem cn_add (i j v w : M.Num) (hi : Rel M cnExp s i v) (hj : Rel M cnExp s j w) :
    Rel M cnExp s (M.add i j) (M.mul v w) := by
  let p := (all (free 1) fun z=>imp (GraphAt cnExp (free 0) z)
    (GraphAt cnExp (add (free 2) (free 0)) (mul (free 3) z))) 0
  let ns : NEnv M := fun k=>if k=0 then w else if k=1 then i else v
  have he (j : M.Num) : Eval M (push j ns) s p ↔
      ∀ z,M.le z w→Rel M cnExp s j z→Rel M cnExp s (M.add i j) (M.mul v z) := by
    simp only [p,ns,all,free,imp,Eval,evalTerm,push]
    constructor
    · intro H z hz hZ
      exact (graphAt_eval M cnExp _ _ _ _ _).mp (H z hz ((graphAt_eval M cnExp _ _ _ _ _).mpr hZ))
    · intro H z hz hZ
      exact (graphAt_eval M cnExp _ _ _ _ _).mpr (H z hz ((graphAt_eval M cnExp _ _ _ _ _).mp hZ))
  have hh := induction_at F HV p ns s
    (by apply (he M.zero).mpr
        intro z hz hZ
        have he := cn_functional F HV s M.zero z M.one hZ (cn_zero M s)
        subst z
        rwa [F.B3,mul_one F HV s])
    (by intro j IH
        apply (he (suc M j)).mpr
        intro z hz hZ
        obtain ⟨u,hu,hU,heq⟩ := cn_backward F HV s j z hZ
        have hu' := le_trans F HV s _ _ _ hu hz
        have hG := (he j).mp IH u hu' hU
        have hNext := cn_forward F HV s _ _ hG
        rw [F.B4,heq,mul_add F HV s]
        exact hNext) j
  exact (he j).mp hh w (le_refl F _) hj

theorem cn_value_mono (i j v w : M.Num) (hi : Rel M cnExp s i v) (hj : Rel M cnExp s j w)
    (h : M.le i j) : M.le v w := by
  obtain ⟨z,hz,hG⟩ := powers_below F HV s cnExp (cn_graphLaws M HV s) j w hj i h
  have he := cn_functional F HV s i z v hG hi
  exact he ▸ hz

theorem cn_value_strict (i j v w : M.Num) (hi : Rel M cnExp s i v) (hj : Rel M cnExp s j w)
    (h : strict M i j) : strict M v w := by
  have hNext := cn_forward F HV s i v hi
  have hle := cn_value_mono F HV s _ _ _ _ hNext hj (suc_le_of_strict F _ _ h)
  have hpos := cn_positive F HV s i v hi
  have hh := add_strict_left F HV s M.zero v v hpos
  rw [F.B3] at hh
  exact strict_le_trans F HV s _ _ _ hh hle

theorem cn_index_mono (i j v w : M.Num) (hi : Rel M cnExp s i v) (hj : Rel M cnExp s j w)
    (h : M.le v w) : M.le i j := by
  rcases F.B10 i j with h'|h'
  · exact h'
  · by_cases he : i=j
    · subst j; exact le_refl F _
    · have hh := cn_value_strict F HV s j i w v hj hi ⟨h',Ne.symm he⟩
      exact False.elim (hh.2 (F.B7 _ _ hh.1 h))

theorem cn_fixed_power (i v : M.Num) (G : Rel M cnExp s i v) (k : Nat) :
    Rel M cnExp s (M.mul (nv M k) i) (powM M v k) := by
  induction k with
  | zero=>
    change Rel M cnExp s (M.mul M.zero i) M.one
    rw [zero_mul F HV s]
    exact cn_zero M s
  | succ k IH=>
    have he : M.mul (nv M (k+1)) i=M.add (M.mul (nv M k) i) i := by
      rw [nv_suc,suc_mul F HV s]
    rw [he]
    exact cn_add F HV s _ _ _ _ IH G

theorem bl_graph_upper (y h i v : M.Num) (H : Bracket M cnExp s y h)
    (G : Rel M cnExp s i v) (hy : strict M y v) : M.le h i := by
  obtain ⟨w,hw,Gw,hyw,hprev⟩ := H
  rcases F.B10 h i with hh|hh
  · exact hh
  · by_cases he:h=i
    · subst i; exact le_refl F _
    · have hi : strict M i h := ⟨hh,Ne.symm he⟩
      rcases hprev with h0|⟨k,hk,z,hz,hke,Gz⟩
      · subst h
        exact False.elim (hi.2 (F.B7 _ _ hi.1 (F.B9 _)))
      · have hik : M.le i k := (F.B11 _ _).mpr (hke.symm ▸ hi)
        have hvz := cn_value_mono F HV s i k v z G Gz hik
        exact False.elim (hy.2 (F.B7 _ _ hy.1 (le_trans F HV s _ _ _ hvz hz)))

theorem bl_graph_lower (y h i v : M.Num) (H : Bracket M cnExp s y h)
    (G : Rel M cnExp s i v) (hy : M.le v y) : strict M i h := by
  obtain ⟨w,hw,Gw,hyw,hprev⟩ := H
  have hstrict := le_strict_trans F HV s _ _ _ hy hyw
  have hle := cn_index_mono F HV s i h v w G Gw hstrict.1
  refine ⟨hle,?_⟩
  intro he
  subst h
  exact hstrict.2 (cn_functional F HV s i v w G Gw)

theorem bracket_positive (y h : M.Num) (H : Bracket M cnExp s y h)
    (hy : strict M M.zero y) : strict M M.zero h := by
  obtain ⟨Z,HZ⟩ := bracket_build F HV s cnExp (cn_graphLaws M HV s) y h H
  exact bitlength_positive F HV s y h Z HZ hy

theorem powM_product (a b : M.Num) (k : Nat) :
    powM M (M.mul a b) k=M.mul (powM M a k) (powM M b k) := by
  induction k with
  | zero=>change M.one=M.mul M.one M.one; rw [one_mul F HV s]
  | succ k ih=>
    change M.mul (powM M (M.mul a b) k) (M.mul a b)=
      M.mul (M.mul (powM M a k) a) (M.mul (powM M b k) b)
    rw [ih,← mul_assoc F HV s (M.mul (powM M a k) (powM M b k)) a b]
    rw [mul_assoc F HV s (powM M a k) (powM M b k) a,
      mul_comm F HV s (powM M b k) a,← mul_assoc F HV s (powM M a k) a (powM M b k),
      mul_assoc F HV s]

theorem powM_nv (a k : Nat) : powM M (nv M a) k=nv M (a^k) := by
  induction k with
  | zero=>exact (nv_one F HV s).symm
  | succ k ih=>
    change M.mul (powM M (nv M a) k) (nv M a)=nv M (a^(k+1))
    rw [ih,nv_mul F,Nat.pow_succ]

/-- Exact numerical host expansion (2x+2)^C, and output circuit size bound
    L≤(2r+2)^D. The original pure bit lengths are represented by brackets. -/
theorem host_guard_transfer (r x L x' hr hx hL hx' : M.Num) (D C p d : Nat)
    (Hr : Bracket M cnExp s r hr) (Hx : Bracket M cnExp s x hx)
    (HL : Bracket M cnExp s L hL) (HX : Bracket M cnExp s x' hx')
    (hrpos : strict M M.zero r) (hxpos : strict M M.zero x)
    (hLbound : M.le L (powM M (M.add (suc M r) (suc M r)) D))
    (hx'eq : x'=powM M (M.add (suc M x) (suc M x)) C)
    (hguard : M.le (powM M hr d) (powM M hx p))
    (hconst : (2*D+1)^d≤C^p) :
    M.le (powM M hL d) (powM M hx' p) := by
  have hr1 := one_le_positive F HV s hr (bracket_positive F HV s r hr Hr hrpos)
  have hxHpos := bracket_positive F HV s x hx Hx hxpos
  obtain ⟨vr,hvr,Gvr,hrvr,hprevR⟩ := Hr
  obtain ⟨vx,hvx,Gvx,hxvx,hprevX⟩ := Hx
  -- First, bound hL by D*(hr+1)+1 using the available next power of r.
  have Gvr2 := cn_forward F HV s hr vr Gvr
  have GvD := cn_fixed_power F HV s (suc M hr) (M.add vr vr) Gvr2 D
  have GvD2 := cn_forward F HV s _ _ GvD
  have hrle := suc_le_of_strict F _ _ hrvr
  have hDle := pow_mono F HV s _ _ D
    (le_trans F HV s _ _ _ (add_le_add_right F HV s _ _ (suc M r) hrle)
      (add_le_add_left F HV s _ _ vr hrle))
  have hLle := le_trans F HV s _ _ _ hLbound hDle
  have hDpos := cn_positive F HV s _ _ GvD
  have hD2 := add_strict_left F HV s M.zero _ (powM M (M.add vr vr) D) hDpos
  rw [F.B3] at hD2
  have hhL := bl_graph_upper F HV s L hL _ _ HL GvD2 (le_strict_trans F HV s _ _ _ hLle hD2)
  have hLscale : M.le hL (M.mul (nv M (2*D+1)) hr) := by
    have hDsplit : suc M (M.mul (nv M D) (suc M hr))=
        M.add (M.mul (nv M D) hr) (suc M (nv M D)) := by
      rw [F.B6,F.B4]
    rw [hDsplit] at hhL
    have hconst1 := mul_mono_left F HV s M.one hr (nv M (D+1)) hr1
    rw [mul_one F HV s,nv_suc] at hconst1
    have hsum := add_le_add_left F HV s _ _ (M.mul (nv M D) hr) hconst1
    rw [← add_mul F HV s,← nv_suc, nv_add F] at hsum
    have he : D+(D+1)=2*D+1 := by omega
    rw [he] at hsum
    exact le_trans F HV s _ _ _ hhL hsum
  -- Next, h_x'≥C*hx using the available predecessor at x.
  have hvxBound : M.le vx (M.add (suc M x) (suc M x)) := by
    rcases hprevX with h0|⟨k,hk,z,hz,hke,Gz⟩
    · exact False.elim (hxHpos.2 h0.symm)
    · have Gz' := cn_forward F HV s k z Gz
      rw [hke] at Gz'
      have heq := cn_functional F HV s hx vx (M.add z z) Gvx Gz'
      rw [heq]
      have hz' := le_suc F _ _ hz
      exact le_trans F HV s _ _ _ (add_le_add_right F HV s _ _ z hz')
        (add_le_add_left F HV s _ _ (suc M x) hz')
  have GvxC := cn_fixed_power F HV s hx vx Gvx C
  have hCbound := pow_mono F HV s _ _ C hvxBound
  rw [← hx'eq] at hCbound
  have hXscale := (bl_graph_lower F HV s x' hx' _ _ HX GvxC hCbound).1
  -- Compare fixed powers across the preserved rational guard.
  have hLpow := pow_mono F HV s _ _ d hLscale
  have hXpow := pow_mono F HV s _ _ p hXscale
  rw [powM_product F HV s,powM_nv F HV s] at hLpow hXpow
  have hh1 := mul_mono_left F HV s _ _ (nv M ((2*D+1)^d)) hguard
  have hh2 := mul_mono F HV s _ _ (powM M hx p) (nv_le F _ _ hconst)
  exact le_trans F HV s _ _ _ hLpow
    (le_trans F HV s _ _ _ hh1 (le_trans F HV s _ _ _ hh2 hXpow))

omit F HV s in
theorem pureGuard_model (M : Model) (n : NEnv M) (s : SEnv M) (p d : Nat) :
    Eval M n s (pureGuard cnExp p d) ↔
      M.le (n 0) (n 1) ∧ strict M M.zero (n 1) ∧
      M.le (powM M (n 2) d) (powM M (n 3) p) ∧
      Bracket M cnExp s (n 0) (n 2) ∧ Bracket M cnExp s (n 1) (n 3) := by
  change (M.le (n 0) (n 1) ∧ strict M M.zero (n 1) ∧
      M.le (evalTerm M n s (powTerm (.var 2) d)) (evalTerm M n s (powTerm (.var 3) p)) ∧
      Eval M n s (pureAt cnExp 0 2) ∧ Eval M n s (pureAt cnExp 1 3)) ↔ _
  rw [powTerm_model,powTerm_model,pureAt_eval,pureAt_eval]
  rfl

def guardEnv {M : Model} (r x hr hx : M.Num) : NEnv M :=
  fun i=>if i=0 then r else if i=1 then x else if i=2 then hr else hx

/-- Actual literal pure guard preservation with fixed polynomial host expansion.
    The new bit lengths are produced from the checked total pure graph. -/
theorem literal_host_padding (r x hr hx L : M.Num) (D C p d : Nat)
    (HG : Eval M (guardEnv r x hr hx) s (pureGuard cnExp p d))
    (hrpos : strict M M.zero r)
    (hL : M.le L (powM M (M.add (suc M r) (suc M r)) D))
    (hDC : D≤C) (hconst : (2*D+1)^d≤C^p) :
    ∃ hL hx',Eval M (guardEnv L (powM M (M.add (suc M x) (suc M x)) C) hL hx') s
      (pureGuard cnExp p d) := by
  obtain ⟨hrx,hxp,hpow,Hr,Hx⟩ := (pureGuard_model M _ s p d).mp HG
  change M.le r x at hrx
  change strict M M.zero x at hxp
  change M.le (powM M hr d) (powM M hx p) at hpow
  change Bracket M cnExp s r hr at Hr
  change Bracket M cnExp s x hx at Hx
  let z := M.add (suc M x) (suc M x)
  let x' := powM M z C
  obtain ⟨hL',_,HL⟩ := bracket_total F HV s cnExp (cn_graphLaws M HV s) L
  obtain ⟨hx',_,HX⟩ := bracket_total F HV s cnExp (cn_graphLaws M HV s) x'
  have hzpos : strict M M.zero z := by
    have hh := strict_le_trans F HV s _ _ _ hxp (le_suc F _ _ (le_refl F _))
    exact strict_le_trans F HV s _ _ _ hh (F.B8 _ _)
  have hLx : M.le L x' := by
    have hrr := suc_le_suc F _ _ hrx
    have hh := le_trans F HV s _ _ _ (add_le_add_right F HV s _ _ (suc M r) hrr)
      (add_le_add_left F HV s _ _ (suc M x) hrr)
    exact le_trans F HV s _ _ _ hL (le_trans F HV s _ _ _
      (pow_mono F HV s _ _ D hh) (pow_exponent_mono F HV s z D C (one_le_positive F HV s z hzpos) hDC))
  have hp := host_guard_transfer F HV s r x L x' hr hx hL' hx' D C p d Hr Hx HL HX hrpos hxp hL rfl hpow hconst
  refine ⟨hL',hx',?_⟩
  apply (pureGuard_model M _ s p d).mpr
  exact ⟨hLx,pow_positive F HV s z C hzpos,hp,HL,HX⟩

omit F HV s in
theorem padding_constant (D p d : Nat) (hp : 0<p) : ∃ C,D≤C ∧ (2*D+1)^d≤C^p := by
  let C:=max D ((2*D+1)^d)
  have hC : (2*D+1)^d≤C := Nat.le_max_right _ _
  have hCpos : 0<C := Nat.lt_of_lt_of_le (Nat.pow_pos (by omega)) hC
  refine ⟨C,Nat.le_max_left _ _,?_⟩
  have hh : C^1≤C^p := Nat.pow_le_pow_right hCpos hp
  rw [Nat.pow_one] at hh
  exact Nat.le_trans hC hh

end ATGPaperIIICNBarePadding
#print axioms ATGPaperIIICNBarePadding.cn_add
#print axioms ATGPaperIIICNBarePadding.cn_value_mono
#print axioms ATGPaperIIICNBarePadding.cn_value_strict
#print axioms ATGPaperIIICNBarePadding.cn_index_mono
#print axioms ATGPaperIIICNBarePadding.cn_fixed_power
#print axioms ATGPaperIIICNBarePadding.bl_graph_upper
#print axioms ATGPaperIIICNBarePadding.bl_graph_lower
#print axioms ATGPaperIIICNBarePadding.bracket_positive
#print axioms ATGPaperIIICNBarePadding.powM_product
#print axioms ATGPaperIIICNBarePadding.powM_nv
#print axioms ATGPaperIIICNBarePadding.host_guard_transfer
#print axioms ATGPaperIIICNBarePadding.pureGuard_model
#print axioms ATGPaperIIICNBarePadding.literal_host_padding
#print axioms ATGPaperIIICNBarePadding.padding_constant
