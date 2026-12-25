import PaperIIIGenericScanHost
import PaperIIICNClosedGuard

namespace ATGPaperIIIGenericScanGrant
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanBlock ATGPaperIIIModNative ATGPaperIIIGenericScanGlobal ATGPaperIIIGenericScanResidue ATGPaperIIIGenericScanHost
open ATGPaperIIIBitGuardModel ATGPaperIIIPureBitLength ATGPaperIIICNExponent
open ATGPaperIIICNBareLaws ATGPaperIIICNBarePadding ATGPaperIIICNBareNative ATGPaperIIICNClosedGuard

def literalCheck (C : Code) : Formula :=
  subBound (fun j=>if j=0 then numeral C.q 0 else if j=1 then numeral (width C.q) 0 else
    if j=2 then .var 4 else .var 0)
    (fun j=>if j=0 then 2 else if j=1 then 0 else 1) (validNativeTraceFormula .search)

def literalAnte (p d : Nat) (E : Bits) : Formula :=
  .and (pureGuard cnExp p d) (.and (fixedWordMatrix E 1)
    ((PaperI.NativeFormula.and (eq (len 0) (succ (free 4))) (bit (free 4) 0)) 0))

def literalGrant (p d : Nat) (E : Bits) (C : Code) : FullFormula :=
  .implies (.bounded (literalAnte p d E)) (.someS (.bounded (literalCheck C)))

def grantEnv {M : Model} (T x hT hx n : M.Num) : NEnv M :=
  fun j=>if j=0 then T else if j=1 then x else if j=2 then hT else if j=3 then hx else n

theorem bracket_string_rebase (M : Model) (s t : SEnv M) (y h : M.Num) :
    Bracket M cnExp s y h ↔ Bracket M cnExp t y h := by
  unfold Bracket
  simp only [rel_env M cnExp cnExp_scoped s t]

theorem pureGuard_string_rebase (M : Model) (n : NEnv M) (s t : SEnv M) (p d : Nat) :
    Eval M n s (pureGuard cnExp p d) ↔ Eval M n t (pureGuard cnExp p d) := by
  rw [pureGuard_model,pureGuard_model]
  simp only [bracket_string_rebase M s t]

theorem grant_check_sem (M : Model) (C : Code) (n : NEnv M) (E W F : M.Str) :
    Eval M n (push W (pairEnv F E)) (literalCheck C) ↔
    Eval M (env (nv M C.q) (nv M (width C.q)) (n 4) (n 0)) (strings E W F)
      (validNativeTraceFormula .search) := by
  unfold literalCheck
  rw [eval_subBound]
  have hn : subNEnv M n (push W (pairEnv F E))
      (fun j=>if j=0 then numeral C.q 0 else if j=1 then numeral (width C.q) 0 else
        if j=2 then .var 4 else .var 0)=env (nv M C.q) (nv M (width C.q)) (n 4) (n 0) := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> by_cases h2:i=2 <;>
      simp [subNEnv,env,h0,h1,h2,numeral,evalNatTerm_generic,evalTerm] <;> rfl
  have hs : subSEnv M (push W (pairEnv F E)) (fun j=>if j=0 then 2 else if j=1 then 0 else 1)=
      strings E W F := by
    funext i
    by_cases h0:i=0 <;> by_cases h1:i=1 <;> simp [subSEnv,strings,pairEnv,push,h0,h1]
  rw [hn,hs]

theorem scan_time_poly (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M) (r : M.Num)
    (hr : strict M M.zero r) :
    M.le (timeM M r) (powM M (M.add (suc M r) (suc M r)) 4) := by
  let BF := basic_facts M HV s
  let a := M.add (suc M r) (suc M r)
  have hr1 : M.le M.one r := one_le_positive BF HV s r hr
  have hr2 : M.le (nv M 2) (suc M r) := by
    change M.le (suc M (nv M 1)) (suc M r)
    rw [nv_one BF HV s]
    exact suc_le_suc BF _ _ hr1
  have h4 : M.le (nv M 4) a := by
    have H := le_trans BF HV s _ _ _ (add_le_add_right BF HV s _ _ (nv M 2) hr2)
      (add_le_add_left BF HV s _ _ _ hr2)
    rw [nv_add BF] at H
    exact H
  have h64 : M.le (nv M 64) (powM M a 3) := by
    have H := pow_mono BF HV s _ _ 3 h4
    rw [powM_nv BF HV s] at H
    exact H
  have hra : M.le r a := le_trans BF HV s _ _ _ (le_suc BF _ _ (le_refl BF _)) (BF.B8 _ _)
  have hh : M.le (M.mul (nv M 64) r) (powM M a 4) :=
    le_trans BF HV s _ _ _ (mul_mono BF HV s _ _ r h64) (mul_mono_left BF HV s _ _ _ hra)
  apply le_trans BF HV s _ _ _ ?_ hh
  unfold timeM
  have H := add_le_add_left BF HV s _ _ (M.mul (nv M 24) r) hr1
  have e : M.add (M.mul (nv M 24) r) r=M.mul (nv M 25) r := by
    have e' := add_mul BF HV s (nv M 24) M.one r
    rw [← nv_one BF HV s,nv_add BF] at e'
    rw [nv_one BF HV s,one_mul BF HV s] at e'
    exact e'.symm
  change M.le (suc M (M.mul (nv M 24) r)) (M.mul (nv M 64) r)
  rw [← BF.B3 (M.mul (nv M 24) r),← BF.B4]
  have hone : suc M M.zero = M.one := nv_one BF HV s
  rw [hone]
  exact le_trans BF HV s _ _ _ (e ▸ H) (mul_mono BF HV s _ _ r (nv_le BF 25 64 (by decide)))

theorem mod_zero_exists (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat) (hm : 0<m) (X : M.Str) :
    ∃ Z,ModSem M m M.zero X Z := by
  let BF := basic_facts M HV (fun _=>X)
  let b := suc M (nv M m)
  obtain ⟨Z,hL,H⟩ := comprehension_of_satisfies M HV
    ((or (eq (free 0) zero) (eq (free 0) (numeral m))) 0)
    (fun _=>M.zero) (fun _=>X) b
  simp only [PaperI.NativeFormula.or,eq,zero,numeral,free,Eval,evalTerm,push,evalNatTerm_generic] at H
  have hmZ := (H (nv M m) ⟨le_suc BF _ _ (le_refl BF _),neq_suc_self BF _⟩).mpr (Or.inr rfl)
  have ea : area M M.zero m=nv M m := by unfold area; change M.mul (nv M 1) (nv M m)=nv M m; rw [nv_mul BF]; simp
  have ei (k : Nat) : index M M.zero m k=nv M k := by
    unfold index
    rw [zero_mul BF HV (fun _=>X),zero_add BF HV (fun _=>X)]
  refine ⟨Z,?_,ea ▸ hmZ,?_,?_,?_⟩
  · rw [ea]; exact BF.B7 _ _ hL (suc_le_of_strict BF _ _ (BF.L1 _ _ hmZ))
  · rw [ei]; exact (H M.zero ⟨BF.B9 _,(BF.B1 _).symm⟩).mpr (Or.inl rfl)
  · intro j hj
    have he : j=M.zero := BF.B7 _ _ hj (BF.B9 _)
    subst j
    refine ⟨0,hm,?_⟩
    intro k hk
    rw [ei,H _ (strict_le_trans BF HV (fun _=>X) _ _ _ (nv_strict BF k m hk)
      (le_suc BF _ _ (le_refl BF _)))]
    constructor
    · rintro (he|he)
      · exact ((numeral_eq BF k 0).mp he).symm
      · exact False.elim ((nv_strict BF k m hk).2 he)
    · intro he; subst k; exact Or.inl rfl
  · intro j hj
    exact False.elim (hj.2 (BF.B7 _ _ hj.1 (BF.B9 _)))

/-- Bare V0 implication from the literal fixed-machine full native grant at the
    same rational guard to the physical modular scanner grant. The host
    parameter changes by a fixed polynomial, not by a new axiom. -/
theorem fixed_scan_implies_mod (M : Model) (HV : Satisfies M V0.Axiom)
    (m p d : Nat) (hm : 0<m) (hp : 0<p)
    (G : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (literalGrant p d (markedCode m) (modCode m)))
    (n : NEnv M) (s : SEnv M) (hg : Eval M n s (closedPureGuard p d)) :
    Holds M n s (modal m) := by
  let BF := basic_facts M HV s
  let r:=n 0
  let x:=n 1
  have hmod : ∃ Z,ModSem M m r (s 0) Z := by
    by_cases hr:r=M.zero
    · rw [hr]; exact mod_zero_exists M HV m hm (s 0)
    · have hrpos : strict M M.zero r := ⟨BF.B9 _,Ne.symm hr⟩
      obtain ⟨a,_,b,_,HG⟩ := (closedPureGuard_eval M n s p d).mp hg
      have hrx : M.le r x := ((pureGuard_model M _ s p d).mp HG).1
      obtain ⟨C,hC,hconst⟩ := padding_constant 4 p d hp
      let T := timeM M r
      let x' := powM M (M.add (suc M x) (suc M x)) C
      obtain ⟨hT,hx,GP⟩ := literal_host_padding BF HV s r x a b T 4 C p d HG hrpos
        (scan_time_poly M HV s r hrpos) hC hconst
      obtain ⟨E,hE,hword⟩ := markedCode_create M HV m s
      obtain ⟨F,hF,hmark,hsensor⟩ := host_sensor M HV r x hrx (s 0)
      let g := grantEnv T x' hT hx (M.mul (nv M 24) x)
      let t := pairEnv F E
      have Hguard : Eval M g t (pureGuard cnExp p d) := by
        apply (pureGuard_string_rebase M g s t p d).mp
        apply (pureGuard_model M g s p d).mpr
        exact (pureGuard_model M (guardEnv T x' hT hx) s p d).mp GP
      have Hante : Eval M g t (literalAnte p d (markedCode m)) := by
        refine ⟨Hguard,hword g t 1 rfl,?_⟩
        exact ⟨hF,hmark⟩
      obtain ⟨W,hW⟩ := G g t Hante
      have Hcheck : Eval M (env (nv M (mq m)) (nv M (width (mq m))) (M.mul (nv M 24) x) T)
          (strings E W F) (validNativeTraceFormula .search) :=
        (grant_check_sem M (modCode m) g E W F).mp hW
      obtain ⟨hRank,V⟩ := generic_valid_scan_frame M HV m _ _ E W F Hcheck
      exact scan_residue_exists M HV m hm r x hrx E W F (s 0) hE hRank V hsensor
  obtain ⟨Z,hZ⟩ := hmod
  refine ⟨Z,?_⟩
  apply (modAt_general M m 1 0 n (push Z s)).mpr
  exact (mod_semantics BF m hm n (fun i=>if i=0 then s 0 else Z)).mpr hZ

theorem fixed_scan_implies_closedNativeH (M : Model) (HV : Satisfies M V0.Axiom)
    (m p d : Nat) (hm : 0<m) (hp : 0<p)
    (G : ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (literalGrant p d (markedCode m) (modCode m))) :
    ∀ n : NEnv M,∀ s : SEnv M,Holds M n s (closedNativeH m p d) := by
  intro n s h
  exact (ATGPaperIIINativeOnly.nativeOnly_iff M HV m hm n s).mpr
    (fixed_scan_implies_mod M HV m p d hm hp G n s h)

end ATGPaperIIIGenericScanGrant
#print axioms ATGPaperIIIGenericScanGrant.bracket_string_rebase
#print axioms ATGPaperIIIGenericScanGrant.pureGuard_string_rebase
#print axioms ATGPaperIIIGenericScanGrant.grant_check_sem
#print axioms ATGPaperIIIGenericScanGrant.scan_time_poly
#print axioms ATGPaperIIIGenericScanGrant.mod_zero_exists
#print axioms ATGPaperIIIGenericScanGrant.fixed_scan_implies_mod
#print axioms ATGPaperIIIGenericScanGrant.fixed_scan_implies_closedNativeH
