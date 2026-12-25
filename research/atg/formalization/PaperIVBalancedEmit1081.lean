import PaperIVBalancedRectTransfer1081

/-! Literal polynomial-size coefficient-array emission for the rectangular
copy compiler. All output bits are decided by a bounded old-language
formula from the actual input, so V0 comprehension produces the genuine
marked word, without counting nonempty row/variable incidences. -/
namespace ATG.PaperIVBalanced1081
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIINativeOnly
open PaperIVBalanced1079

def outRows (r m : E) : E := add m (mul m (succ r))
def outRowsM (M : Model) (r m : M.Num) := M.add m (M.mul m (suc M r))
def outAddress (D k t i j : E) : E :=
  add (mul (add (mul (add (mul (numeral 3) k) t) D) i) D) j
def outAddressM (M : Model) (D k t i j : M.Num) :=
  M.add (M.mul (M.add (M.mul (M.add (M.mul (nv M 3) k) t) D) i) D) j
def outArea (r m : E) : E :=
  mul (mul (mul (numeral 3) (outRows r m)) (rectArea r m)) (rectArea r m)
def outAreaM (M : Model) (r m : M.Num) :=
  M.mul (M.mul (M.mul (nv M 3) (outRowsM M r m)) (rectAreaM M r m)) (rectAreaM M r m)

def oldMonomialBit (u r m : E) : P :=
  existsN m fun k=>and (lt k m)
    (existsN (numeral 2) fun t=>existsN r fun i=>existsN r fun j=>
      and (bit (coefficient r k t i j) 0)
        (eq u (outAddress (rectArea r m) k t (rectPos r (succ k) i) (rectPos r (succ k) j))))

def linkMonomialBit (u r m : E) : P :=
  existsN m fun k=>and (lt k m)
    (existsN r fun i=>
      let row:=add m (rectPos r k i)
      let prev:=rectPos r k i
      let next:=rectPos r (succ k) i
      or (eq u (outAddress (rectArea r m) row zero prev prev))
        (eq u (outAddress (rectArea r m) row one next next)))

def emitBit (u r m : E) : P :=
  or (eq u (outArea r m)) (or (oldMonomialBit u r m) (linkMonomialBit u r m))

def EmittedOld (M : Model) (r m u : M.Num) (I : M.Str) : Prop :=
  ∃ k,M.le k m ∧ strict M k m ∧ ∃ t,M.le t (nv M 2) ∧
    ∃ i,M.le i r ∧ ∃ j,M.le j r ∧ M.bit (coeffM M r k t i j) I ∧
      u=outAddressM M (rectAreaM M r m) k t (rectPosM M r (suc M k) i) (rectPosM M r (suc M k) j)

def EmittedLink (M : Model) (r m u : M.Num) : Prop :=
  ∃ k,M.le k m ∧ strict M k m ∧ ∃ i,M.le i r ∧
    let row:=M.add m (rectPosM M r k i)
    let prev:=rectPosM M r k i
    let next:=rectPosM M r (suc M k) i
    u=outAddressM M (rectAreaM M r m) row M.zero prev prev ∨
      u=outAddressM M (rectAreaM M r m) row M.one next next

def EmittedWord (M : Model) (r m : M.Num) (I O : M.Str) : Prop :=
  M.length O=suc M (outAreaM M r m) ∧ M.bit (outAreaM M r m) O ∧
    ∀ u,strict M u (suc M (outAreaM M r m))→
      (M.bit u O ↔ u=outAreaM M r m ∨ EmittedOld M r m u I ∨ EmittedLink M r m u)

theorem emit_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s ((emitBit (free 0) (free 1) (free 2)) 0) ↔
      n 0=outAreaM M (n 1) (n 2) ∨ EmittedOld M (n 1) (n 2) (n 0) (s 0) ∨
        EmittedLink M (n 1) (n 2) (n 0) := by
  simp [emitBit,oldMonomialBit,linkMonomialBit,outRows,outRowsM,outAddress,outAddressM,outArea,outAreaM,
    rectArea,rectAreaM,rectPos,rectPosM,coefficient,coeffM,PaperIVBalanced1079.dim,
    EmittedOld,EmittedLink,strict,all,existsN,free,bit,eq,le,lt,
    PaperI.NativeFormula.and,PaperI.NativeFormula.or,add,mul,one,zero,succ,numeral,
    Eval,evalTerm,push,evalNatTerm_generic,suc,nv]

theorem emitWord_exists (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    ∃ O,EmittedWord M (n 0) (n 1) (s 0) O := by
  let F:=basic_facts M HV s
  let A:=outAreaM M (n 0) (n 1)
  let b:=suc M A
  obtain ⟨O,hO,h⟩:=comprehension_of_satisfies M HV ((emitBit (free 0) (free 1) (free 2)) 0) n s b
  have hsem (u : M.Num) (hu : strict M u b) :
      M.bit u O ↔ u=A ∨ EmittedOld M (n 0) (n 1) u (s 0) ∨ EmittedLink M (n 0) (n 1) u :=
    (h u hu).trans ((emit_semantics M (push u n) s))
  have hmark: M.bit A O:=(hsem _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have hlen : M.length O=b :=
    F.B7 _ _ hO (suc_le_of_strict F _ _ (F.L1 _ _ hmark))
  exact ⟨O,hlen,hmark,hsem⟩

theorem outAddress_injective (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (D k k' t t' i i' j j' : M.Num)
    (ht : M.le t (nv M 2)) (ht' : M.le t' (nv M 2)) (hi : strict M i D) (hi' : strict M i' D)
    (hj : strict M j D) (hj' : strict M j' D)
    (h : outAddressM M D k t i j=outAddressM M D k' t' i' j') :
    k=k' ∧ t=t' ∧ i=i' ∧ j=j' := by
  let F:=basic_facts M HV s
  obtain ⟨h1,hj⟩:=rect_unique_general F HV s _ _ j j' D hj hj' h
  obtain ⟨h2,hi⟩:=rect_unique_general F HV s _ _ i i' D hi hi' h1
  rw [mul_comm F HV s (nv M 3) k,mul_comm F HV s (nv M 3) k'] at h2
  obtain ⟨hk,ht⟩:=rect_unique_general F HV s k k' t t' (nv M 3) ((F.B11 _ _).mp ht) ((F.B11 _ _).mp ht') h2
  exact ⟨hk,ht,hi,hj⟩

theorem outAddress_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k t i j : M.Num) (hk : strict M k (outRowsM M r m))
    (ht : M.le t (nv M 2)) (hi : strict M i (rectAreaM M r m)) (hj : strict M j (rectAreaM M r m)) :
    strict M (outAddressM M (rectAreaM M r m) k t i j) (outAreaM M r m) := by
  let F:=basic_facts M HV s
  let D:=rectAreaM M r m
  let q:=outRowsM M r m
  have h1 := rect_inside_general F HV s k k t (nv M 3) (le_refl F _) ((F.B11 _ _).mp ht)
  have h1' : strict M (M.add (M.mul (nv M 3) k) t) (M.mul (nv M 3) q) := by
    rw [mul_comm F HV s (nv M 3) k,mul_comm F HV s (nv M 3) q]
    exact strict_le_trans F HV s _ _ _ h1 (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hk))
  have h2 := rect_inside_general F HV s _ _ i D (le_refl F (M.add (M.mul (nv M 3) k) t)) hi
  have h2' := strict_le_trans F HV s _ _ _ h2 (mul_mono F HV s _ _ D (suc_le_of_strict F _ _ h1'))
  have h3 := rect_inside_general F HV s _ _ j D
    (le_refl F (M.add (M.mul (M.add (M.mul (nv M 3) k) t) D) i)) hj
  exact strict_le_trans F HV s _ _ _ h3 (mul_mono F HV s _ _ D (suc_le_of_strict F _ _ h2'))

end ATG.PaperIVBalanced1081
