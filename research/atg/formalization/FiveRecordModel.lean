import FiveBoundedRecord
namespace ATG.FiveBoundedRecord
open ATG.TwoSorted FullFormula
open ATG.FivePowerQuotient ATG.FiveFlatCode ATG.FiveSquaringRecord Polynomial
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.PowerGrammarHorizon ATG.StandardV0 Filter
open scoped BigOperators
local instance : Fact (Nat.Prime 5) := ⟨by decide⟩
noncomputable section

theorem val_le4 (x : F5) : x.val≤4 := by
  have h := ZMod.val_lt x
  omega

theorem sameMod_of_field (a b : Nat) (ha : a≤20) (hb : b≤20) (h : (a:F5)=(b:F5)) :
    SameMod a b := by
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast,ZMod.val_natCast] at he
  have hm : a%5≤4 := by omega
  refine ⟨a%5,hm,a/5,by omega,b/5,by omega,?_,?_⟩
  · omega
  · omega

def WireData := Nat → Nat → Nat → Nat → F5

/-- A genuine finite bit word with one true bit per allowable cell. -/
def encode (n d : Nat) (g : WireData) : List Bool := by
  classical
  exact List.ofFn (fun x : Fin (pairN (addrN 3 (n+1) (d+d) (d+d+1)) 4+1) =>
    if ∃ t≤3, ∃ i≤n+1, ∃ j≤d+d, ∃ k≤d+d+1,
      x.val = pairN (addrN t i j k) (g t i j k).val then true else false)

theorem encode_cell {n d : Nat} {g : WireData} {t i j k v : Nat}
    (ht : t≤3) (hi : i≤n+1) (hj : j≤d+d) (hk : k≤d+d+1) (hv : v≤4) :
    Cell (encode n d g) t i j k v ↔ v=(g t i j k).val := by
  classical
  have hb : pairN (addrN t i j k) v < pairN (addrN 3 (n+1) (d+d) (d+d+1)) 4+1 := by
    apply Nat.lt_succ_of_le
    apply pair_monotone _ hv
    unfold addrN
    exact pair_monotone (pair_monotone (pair_monotone ht hi) hj) hk
  unfold Cell encode rawBit
  rw [List.getElem?_ofFn]
  simp only [hb,dif_pos,Option.getD_some,ite_eq_left_iff, Bool.false_eq_true,imp_false,not_not]
  constructor
  · rintro ⟨t',ht',i',hi',j',hj',k',hk',he⟩
    obtain ⟨haddr,hv⟩ := pair_injective he
    obtain ⟨hpair,hk'⟩ := pair_injective haddr
    obtain ⟨hpair',hj'⟩ := pair_injective hpair
    obtain ⟨ht',hi'⟩ := pair_injective hpair'
    subst t' i' j' k'
    exact hv
  · intro he
    exact ⟨t,ht,i,hi,j,hj,k,hk,by rw [he]⟩

theorem encoded_full (n d : Nat) (g : WireData) : Full n d (encode n d g) := by
  intro t ht i hi j hj k hk
  exact ⟨(g t i j k).val,val_le4 _,fun v hv=>encode_cell ht hi hj hk hv⟩

theorem encode_value {n d : Nat} {g : WireData} {t i j k v : Nat}
    (ht : t≤3) (hi : i≤n+1) (hj : j≤d+d) (hk : k≤d+d+1) (hv : v≤4)
    (he : g t i j k=(v:F5)) : Cell (encode n d g) t i j k v := by
  apply (encode_cell ht hi hj hk hv).mpr
  rw [he,ZMod.val_natCast_of_lt (by omega : v<5)]

def encR (n i : Nat) : F5[X] := coeffPoly (powRow n i)
def encQ (n i : Nat) : F5[X] := coeffPoly (quotientRow n i)
def encF (n : Nat) : F5[X] := modulus (exactModulusWord n)

def witnessData (n : Nat) : WireData := fun t i j k =>
  if t=0 then (encR n i).coeff j
  else if t=1 then (encQ n i).coeff j
  else if t=2 then (encF n).coeff j
  else ∑ l ∈ Finset.range k, ((encR n i).coeff l * (encR n i).coeff (j-l) -
    (encQ n i).coeff l * (encF n).coeff (j-l))

theorem encR_degree (n i : Nat) : (encR n i).natDegree < 2^(n+1) := by
  unfold encR
  by_cases he : powRow n i=[]
  · rw [he]
    simp [coeffPoly]
  · exact (coeffPoly_degree_lt _ he).trans_le (powRow_bound _ _)

theorem encQ_degree (n i : Nat) : (encQ n i).natDegree < 2^(n+1) := by
  unfold encQ
  by_cases he : quotientRow n i=[]
  · rw [he]
    simp [coeffPoly]
  · exact (coeffPoly_degree_lt _ he).trans_le (quotientRow_bound _ _)

theorem encF_degree (n : Nat) : (encF n).natDegree=2^(n+1) := by
  unfold encF
  rw [modulus_degree _ (by simp [exactModulusWord]),exact_modulus_length]

theorem encF_leading (n : Nat) : (encF n).coeff (2^(n+1))=1 := by
  unfold encF
  rw [exact_modulus,coeff_sub,coeff_X_pow, if_pos rfl,coeff_C,if_neg (by positivity : 2^(n+1)≠0),sub_zero]

theorem accumulator_final (n i j : Nat) (hi : i≤n) :
    witnessData n 3 i j (j+1)=(encR n (i+1)).coeff j := by
  have hh := congrArg (fun p : F5[X]=>p.coeff j) (actual_squaring_step n i (by omega))
  change ((encR n i)^2).coeff j =
    (encR n (i+1)+encQ n i*encF n).coeff j at hh
  rw [pow_two,coeff_add,coeff_mul,coeff_mul] at hh
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (encR n i).coeff a*(encR n i).coeff b)] at hh
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => (encQ n i).coeff a*(encF n).coeff b)] at hh
  simp only [witnessData,show ¬3=0 by decide,show ¬3=1 by decide,show ¬3=2 by decide,if_false,Finset.sum_sub_distrib]
  exact sub_eq_iff_eq_add.mpr hh

theorem data_recurrence (n i j k l : Nat) (h : k+l=j) :
    witnessData n 3 i j k + witnessData n 0 i k 0 * witnessData n 0 i l 0 =
     witnessData n 3 i j (k+1) + witnessData n 1 i k 0 * witnessData n 2 0 l 0 := by
  simp only [witnessData,show ¬3=0 by decide,show ¬3=1 by decide,show ¬3=2 by decide,if_false,
    if_pos, show ¬1=0 by decide,show ¬2=0 by decide,show ¬2=1 by decide,Finset.sum_range_succ]
  have he : j-k=l := by omega
  rw [he]
  ring

theorem standard_check_witness (n : Nat) : ∃ d W, Check n d W := by
  let d := 2^(n+1)
  let g := witnessData n
  let W := encode n d g
  have hp : 0<d := Nat.two_pow_pos _
  refine ⟨d,W,encoded_full n d g,⟨hp,?_,?_,?_⟩,⟨?_,?_⟩,?_⟩
  · intro i hi j hj hle
    constructor
    · apply encode_value (by decide : 0≤3) hi hj (by omega) (by decide : 0≤4)
      simp only [g,witnessData,if_pos rfl,Nat.cast_zero]
      exact coeff_eq_zero_of_natDegree_lt ((encR_degree n i).trans_le hle)
    · apply encode_value (by decide : 1≤3) hi hj (by omega) (by decide : 0≤4)
      simp only [g,witnessData,if_neg (by decide : ¬1=0),if_pos rfl,Nat.cast_zero]
      exact coeff_eq_zero_of_natDegree_lt ((encQ_degree n i).trans_le hle)
  · apply encode_value (by decide : 2≤3) (by omega) (by omega) (by omega) (by decide : 1≤4)
    simpa [g,witnessData] using encF_leading n
  · intro j hj hlt
    apply encode_value (by decide : 2≤3) (by omega) hj (by omega) (by decide : 0≤4)
    simp only [g,witnessData,if_neg (by decide : ¬2=0),if_neg (by decide : ¬2=1),if_pos rfl,Nat.cast_zero]
    exact coeff_eq_zero_of_natDegree_lt ((encF_degree n).symm ▸ hlt)
  · apply encode_value (by decide : 0≤3) le_rfl (by omega) (by omega) (by decide : 2≤4)
    simp [g,witnessData,encR,powRow_poly]
  · intro j hj hj0
    apply encode_value (by decide : 0≤3) le_rfl hj (by omega) (by decide : 0≤4)
    simp [g,witnessData,encR,powRow_poly,coeff_C,show j≠0 by omega]
  · intro i hi j hj
    refine ⟨?_,?_,?_⟩
    · apply encode_value (by decide : 3≤3) (by omega) hj (by omega) (by decide : 0≤4)
      simp [g,witnessData]
    · let v := (g 3 i j (j+1)).val
      refine ⟨v,val_le4 _,?_,?_⟩
      · exact (encode_cell (by decide : 3≤3) (by omega) hj (by omega) (val_le4 _)).mpr rfl
      · apply encode_value (by decide : 0≤3) (by omega) hj (by omega) (val_le4 _)
        change (encR n (i+1)).coeff j = (v:F5)
        rw [show (v:F5)=g 3 i j (j+1) by exact ZMod.natCast_zmod_val _]
        exact (accumulator_final n i j hi).symm
    · intro k hk l hl he
      let a := (g 0 i k 0).val
      let b := (g 0 i l 0).val
      let c := (g 1 i k 0).val
      let e := (g 2 0 l 0).val
      let u := (g 3 i j k).val
      let v := (g 3 i j (k+1)).val
      have ha : a≤4 := val_le4 _
      have hb : b≤4 := val_le4 _
      have hc : c≤4 := val_le4 _
      have he' : e≤4 := val_le4 _
      have hu : u≤4 := val_le4 _
      have hv : v≤4 := val_le4 _
      refine ⟨a,ha,b,hb,c,hc,e,he',u,hu,v,hv,
        (encode_cell (by decide : 0≤3) (by omega) (by omega) (by omega) ha).mpr rfl,
        (encode_cell (by decide : 0≤3) (by omega) (by omega) (by omega) hb).mpr rfl,
        (encode_cell (by decide : 1≤3) (by omega) (by omega) (by omega) hc).mpr rfl,
        (encode_cell (by decide : 2≤3) (by omega) (by omega) (by omega) he').mpr rfl,
        (encode_cell (by decide : 3≤3) (by omega) hj (by omega) hu).mpr rfl,
        (encode_cell (by decide : 3≤3) (by omega) hj (by omega) hv).mpr rfl,?_⟩
      have hmul1 := Nat.mul_le_mul ha hb
      have hmul2 := Nat.mul_le_mul hc he'
      apply sameMod_of_field _ _ (by omega) (by omega)
      push_cast
      dsimp [a,b,c,e,u,v]
      simp only [ZMod.natCast_zmod_val]
      exact data_recurrence n i j k l he

#print axioms encode_cell
#print axioms encoded_full
#print axioms encode_value
#print axioms encR_degree
#print axioms encQ_degree
#print axioms encF_degree
#print axioms encF_leading
#print axioms accumulator_final
#print axioms data_recurrence
#print axioms sameMod_of_field
#print axioms standard_check_witness
end
end ATG.FiveBoundedRecord

namespace ATG.FiveBoundedRecord
open ATG.TwoSorted FullFormula
open ATG.MonotoneTV0 ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.NonstandardArithmetic ATG.PowerGrammarHorizon ATG.StandardV0 Filter
noncomputable section

theorem check_trim (n d : Nat) (W : List Bool) :
    Check n d (trim W) ↔ Check n d W := by
  simp only [Check,Full,Shape,Terminal,Steps,LocalStep,Cell,R,Q,F,A,trim_bit]

def FiveSentence : FullFormula := .allN (.someN (.someS (.bounded Syn.check)))

set_option maxRecDepth 2000 in
set_option maxHeartbeats 2000000 in
theorem check_scope : formulaScoped 2 1 Syn.check := by
  simp [Syn.check,Syn.full,Syn.shape,Syn.terminal,Syn.step,Syn.localStep,Syn.sameMod,
    Syn.R,Syn.Q,Syn.F,Syn.A,Syn.mark,Syn.addr,Syn.N,Syn.DD,Syn.D,
    PaperI.NativeFormula.and,PaperI.NativeFormula.all,PaperI.NativeFormula.existsN,
    PaperI.NativeFormula.iff,PaperI.NativeFormula.imp,PaperI.NativeFormula.lt,
    PaperI.NativeFormula.le,PaperI.NativeFormula.eq,PaperI.NativeFormula.free,
    PaperI.NativeFormula.succ,PaperI.NativeFormula.add,PaperI.NativeFormula.mul,
    PaperI.NativeFormula.zero,PaperI.NativeFormula.one,PaperI.NativeFormula.numeral,
    PaperI.NativeFormula.natTerm,formulaScoped,termScoped,pairT]

/-- Standard truth in the actual canonical two-sorted finite-string model. -/
theorem std_five_sentence (n : NEnv stdCanonical) (s : SEnv stdCanonical) :
    Holds stdCanonical n s FiveSentence := by
  intro a
  obtain ⟨d,W,h⟩ := standard_check_witness a
  let X : stdCanonical.Str := ⟨trim W,trim_canon W⟩
  have hx := (check_trim a d W).mpr h
  have he := (formula_standard a d (trim W)).mpr hx
  refine ⟨d,X,?_⟩
  apply (std_absoluteness Syn.check _ _).mpr
  apply (formula_local Syn.check check_scope
    (n:=env a d) (n':=stdInclusion.nImage (push d (push a n)))
    (s:=fun _=>trim W) (s':=stdInclusion.sImage (push X s)) ?_ ?_).mp he
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with | zero => rfl | succ i => omega
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => omega

def inputCut : canonicalCut.Num := ⟨ofSeq depth,⟨2,leM_refl _⟩⟩

theorem cut_no_five_witness :
    ¬ ∃ (d : canonicalCut.Num) (W : canonicalCut.Str),
      Eval canonicalCut (fun j=>if j=0 then d else inputCut) (fun _=>W) Syn.check := by
  rintro ⟨d,W,h⟩
  obtain ⟨f,hf⟩ := exists_seq d.val
  obtain ⟨g,hg⟩ := Quotient.exists_rep W.val
  let nr : NR := fun j i=>if j=0 then f i else depth i
  let sr : SR := fun _=>g
  have hn : Nrep nr = canonicalInclusion.nImage (fun j=>if j=0 then d else inputCut) := by
    funext j
    by_cases hj : j=0 <;> simp [Nrep,nr,InitialEmbedding.nImage,canonicalInclusion,hj,hf,inputCut]
  have hs : Srep sr = canonicalInclusion.sImage (fun _=>W) := by
    funext j
    exact hg
  have hh := (canonical_absoluteness Syn.check _ _).mp h
  rw [←hn,←hs,bounded_los] at hh
  have hl : ∀ᶠ i in (U : Filter Nat), 2^(depth i+1)≤f i :=
    hh.mono fun i hi=>check_degree_lower ((formula_standard (depth i) (f i) (g i)).mp (by
      change Eval stdModel (env (depth i) (f i)) (fun _=>g i) Syn.check at hi
      exact hi))
  obtain ⟨k,hk⟩ := d.property
  have hu : ∀ᶠ i in (U : Filter Nat), f i ≤ (i+2)^k :=
    (leM_seq _ _).mp (hf ▸ hk)
  have hnot : ∀ᶠ i in (U : Filter Nat), False :=
    ((hl.and hu).and (polynomial_below_grammar_horizon k)).mono fun i hi=>by omega
  exact Filter.eventually_const.mp hnot

theorem cut_five_false (n : NEnv canonicalCut) (s : SEnv canonicalCut) :
    ¬ Holds canonicalCut n s FiveSentence := by
  intro h
  obtain ⟨d,W,hw⟩ := h inputCut
  apply cut_no_five_witness
  refine ⟨d,W,?_⟩
  apply (formula_local Syn.check check_scope
    (n:=push d (push inputCut n)) (n':=fun j=>if j=0 then d else inputCut)
    (s:=push W s) (s':=fun _=>W) ?_ ?_).mp hw
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => cases i with | zero => rfl | succ i => omega
  · intro i hi
    cases i with
    | zero => rfl
    | succ i => omega

theorem FiveSentence_TV0_independent :
    ¬ Provable TV0Axiom FiveSentence ∧ ¬ Provable TV0Axiom (.not FiveSentence) := by
  constructor
  · let raw := ofStrings (fun _=>[])
    have hc : CanonS raw := (canonS_rep _).mpr (Filter.Eventually.of_forall fun _=>Or.inl rfl)
    have hp : Poly (Len raw) := std_poly 0
    let s : SEnv canonicalCut := fun _=>⟨raw,hc,hp⟩
    exact countermodel_nonproof canonicalCut cut_satisfies_TV0 (fun _=>inputCut) s
      (cut_five_false _ s)
  · let n : NEnv stdCanonical := fun _=>stdCanonical.zero
    let s : SEnv stdCanonical := fun _=>⟨[],Or.inl rfl⟩
    exact countermodel_nonproof stdCanonical std_satisfies_TV0 n s
      (fun hn=>hn (std_five_sentence n s))

#print axioms check_trim
#print axioms check_scope
#print axioms std_five_sentence
#print axioms cut_no_five_witness
#print axioms cut_five_false
#print axioms FiveSentence_TV0_independent
end
end ATG.FiveBoundedRecord
