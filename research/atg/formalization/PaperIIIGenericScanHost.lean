import PaperIIIGenericScanResidue

namespace ATGPaperIIIGenericScanHost
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.Native PaperI.NativeFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIV0Mod
open ATGPaperIIICNBarePow ATGPaperIIIGenericScanRank ATGPaperIIIGenericScanRows ATGPaperIIIGenericScanStep ATGPaperIIIGenericScanBlock ATGPaperIIIModNative ATGPaperIIIGenericScanGlobal ATGPaperIIITrace ATGPaperIIINativeScanFormula

theorem fixedOne_model (M : Model) (L : List Nat) (k : E) (d : Nat) (n : NEnv M) (s : SEnv M) :
    Eval M n s (fixedOne L k d) ↔ ∃ j∈L,evalTerm M n s (k d)=nv M j := by
  induction L with
  | nil=>simp [fixedOne,Eval]
  | cons a as ih=>
    simp only [fixedOne,PaperI.NativeFormula.or,eq,numeral,Eval,evalNatTerm_generic]
    change (evalTerm M n s (k d)=nv M a ∨ Eval M n s (fixedOne as k d)) ↔ _
    rw [ih]
    simp [List.mem_cons,or_and_right,exists_or]

def fixedWordMatrix (L : Bits) (j : Nat) : Formula :=
  (PaperI.NativeFormula.and (eq (len j) (numeral L.length))
    (all (numeral L.length) fun i=>imp (lt i (numeral L.length))
      (iff (bit i j) (fixedOne (trueIndices L) i)))) 0

theorem fixedWord_create (M : Model) (HV : Satisfies M V0.Axiom) (L : Bits) (s : SEnv M)
    (hmark : ∃ k,L.length=k+1 ∧ bitAt L k) :
    ∃ E,FixedBits M E L ∧ ∀ (n : NEnv M) (s' : SEnv M) (j : Nat), s' j=E→Eval M n s' (fixedWordMatrix L j) := by
  let BF := basic_facts M HV s
  obtain ⟨E,hL,H⟩ := comprehension_of_satisfies M HV (fixedOne (trueIndices L) (free 0) 0)
    (fun _=>M.zero) s (nv M L.length)
  have HB (u : M.Num) (hu : strict M u (nv M L.length)) :
      M.bit u E ↔ ∃ k∈trueIndices L,u=nv M k := by
    rw [H u hu, fixedOne_model]
    rfl
  obtain ⟨k,hk,hb⟩ := hmark
  have hkb : k<L.length := by omega
  have hmem : k∈trueIndices L := by
    unfold trueIndices
    simpa [hkb,bitAt] using hb
  have hbE := (HB _ (nv_strict BF k _ hkb)).mpr ⟨k,hmem,rfl⟩
  have heL : M.length E=nv M L.length := by
    apply BF.B7 _ _ hL
    rw [hk,nv_suc]
    exact suc_le_of_strict BF _ _ (BF.L1 _ _ hbE)
  refine ⟨E,?_,?_⟩
  · intro j
    by_cases hj:j<L.length
    · rw [HB _ (nv_strict BF j _ hj)]
      constructor
      · rintro ⟨i,hi,he⟩
        have eqj := (numeral_eq BF _ _).mp he
        subst i
        simpa [trueIndices,hj,bitAt] using hi
      · intro hb
        exact ⟨j,by simpa [trueIndices,hj,bitAt] using hb,rfl⟩
    · have hle : M.le (M.length E) (nv M j) := by rw [heL]; exact nv_le BF _ _ (by omega)
      have hn : ¬M.bit (nv M j) E := fun h=>(BF.L1 _ _ h).2 (BF.B7 _ _ (BF.L1 _ _ h).1 hle)
      have hfalse : ¬bitAt L j := by
        simp [bitAt,List.getD_eq_getElem?_getD,List.getElem?_eq_none_iff.mpr (by omega : L.length≤j)]
      exact ⟨fun h=>False.elim (hn h),fun h=>False.elim (hfalse h)⟩
  · intro n s' j he
    simp only [fixedWordMatrix,PaperI.NativeFormula.and,eq,len,numeral,all,imp,lt,iff,
      bit,Eval,evalTerm,push,evalNatTerm_generic]
    rw [he]
    refine ⟨heL,?_⟩
    intro i hi hs
    rw [fixedOne_model]
    exact ⟨(HB i hs).mp,(HB i hs).mpr⟩

theorem markedCode_create (M : Model) (HV : Satisfies M V0.Axiom) (m : Nat) (s : SEnv M) :
    ∃ E,FixedBits M E (markedCode m) ∧
      ∀ (n : NEnv M) (s' : SEnv M) (j : Nat), s' j=E→Eval M n s' (fixedWordMatrix (markedCode m) j) := by
  apply fixedWord_create M HV _ s
  let L := List.replicate (mq m) true++false::(modRows m).flatMap (rowWord (mq m))
  refine ⟨L.length,by change (mark L).length=L.length+1; simp [mark],?_⟩
  change bitAt (mark L) L.length
  simp [bitAt,mark]

def hostBit (b : Bool) := trueIndices (if b then clause1 else clause0)
def hostMatrix : Formula :=
  let u:=free 0
  let x:=free 1
  (or (eq u (mul (numeral 24) x))
    (existsN x fun j=>and (lt j x)
      (existsN (numeral 23) fun k=>and (eq u (add (mul (numeral 24) j) k))
        (or (and (bit j 0) (fixedOne (hostBit true) k))
            (and (PaperI.NativeFormula.not (bit j 0)) (fixedOne (hostBit false) k)))))) 0

theorem host_create (M : Model) (HV : Satisfies M V0.Axiom) (x : M.Num) (X : M.Str) :
    ∃ F,M.length F=suc M (M.mul (nv M 24) x) ∧ M.bit (M.mul (nv M 24) x) F ∧
      ∀ j,strict M j x→∀ k<24,
        (M.bit (posM M j k) F ↔ blockBit (readBit M X j) k=true) := by
  classical
  let s : SEnv M := fun _=>X
  let BF := basic_facts M HV s
  let b := suc M (M.mul (nv M 24) x)
  obtain ⟨F,hL,H⟩ := comprehension_of_satisfies M HV hostMatrix (fun _=>x) s b
  simp only [hostMatrix,existsN,eq,lt,bit,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,add,mul,numeral,free,Eval,evalTerm,push,evalNatTerm_generic] at H
  have hmark := (H _ ⟨le_suc BF _ _ (le_refl BF _),neq_suc_self BF _⟩).mpr (Or.inl rfl)
  refine ⟨F,BF.B7 _ _ hL (suc_le_of_strict BF _ _ (BF.L1 _ _ hmark)),hmark,?_⟩
  intro j hj k hk
  have hpos := pos_bound M HV s j x hj k hk
  have H' := H (posM M j k) (strict_le_trans BF HV s _ _ _ hpos (le_suc BF _ _ (le_refl BF _)))
  have hm (v : Bool) : k∈hostBit v ↔ blockBit v k=true := by
    cases v <;> simp [hostBit,trueIndices,blockBit,clause0_length,clause1_length,hk]
  constructor
  · intro hb
    rcases H'.mp hb with he|⟨i,_,hi,l,hl,he,hdata⟩
    · exact False.elim (hpos.2 he)
    · have hlt : strict M l (nv M 24) := le_strict_trans BF HV s _ _ _ hl (nv_strict BF 23 24 (by decide))
      unfold posM at he
      change M.add (M.mul (nv M 24) j) (nv M k)=M.add (M.mul (nv M 24) i) l at he
      rw [mul_comm BF HV s (nv M 24) j,mul_comm BF HV s (nv M 24) i] at he
      obtain ⟨hij,hkl⟩ := rect_unique BF HV s j i (nv M k) l 24 (nv_strict BF _ _ hk) hlt he
      subst i; subst l
      rcases hdata with ⟨hx,hv⟩|⟨hx,hv⟩
      · rw [fixedOne_model] at hv
        obtain ⟨a,ha,he⟩ := hv
        have he' := (numeral_eq BF _ _).mp he
        subst a
        change M.bit j X at hx
        simpa [readBit,hx] using (hm true).mp ha
      · rw [fixedOne_model] at hv
        obtain ⟨a,ha,he⟩ := hv
        have he' := (numeral_eq BF _ _).mp he
        subst a
        change ¬M.bit j X at hx
        simpa [readBit,hx] using (hm false).mp ha
  · intro hb
    apply H'.mpr
    right
    refine ⟨j,hj.1,hj,nv M k,nv_le BF _ _ (by omega),rfl,?_⟩
    by_cases hx : M.bit j X
    · left
      refine ⟨hx,?_⟩
      rw [fixedOne_model]
      exact ⟨k,(hm true).mpr (by simpa [readBit,hx] using hb),rfl⟩
    · right
      refine ⟨hx,?_⟩
      rw [fixedOne_model]
      exact ⟨k,(hm false).mpr (by simpa [readBit,hx] using hb),rfl⟩

theorem host_sensor (M : Model) (HV : Satisfies M V0.Axiom) (r x : M.Num) (hrx : M.le r x) (X : M.Str) :
    ∃ F,M.length F=suc M (M.mul (nv M 24) x) ∧ M.bit (M.mul (nv M 24) x) F ∧
      ∀ j,strict M j r→(M.bit (posM M j 5) F ↔ M.bit j X) := by
  classical
  let BF := basic_facts M HV (fun _=>X)
  obtain ⟨F,hL,hmark,H⟩ := host_create M HV x X
  refine ⟨F,hL,hmark,?_⟩
  intro j hj
  rw [H j (strict_le_trans BF HV (fun _=>X) _ _ _ hj hrx) 5 (by decide),blockBit_sixth]
  simp [readBit]

end ATGPaperIIIGenericScanHost
#print axioms ATGPaperIIIGenericScanHost.fixedOne_model
#print axioms ATGPaperIIIGenericScanHost.fixedWord_create
#print axioms ATGPaperIIIGenericScanHost.markedCode_create
#print axioms ATGPaperIIIGenericScanHost.host_create
#print axioms ATGPaperIIIGenericScanHost.host_sensor
