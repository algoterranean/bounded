import PaperIVBalancedUniform1082

/-! A literal bounded model gate-row source compiler. Four input strings
encode left, right, output one-hot wire tables and AND/XOR row tags.
Coordinates are actual model numbers; no externally supplied circuit
evaluation, no arbitrary higher-order row map. All emission is bounded
comprehension in the old two-sorted language. -/
namespace ATG.PaperIVBalanced1083
open ATG.TwoSorted FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open PaperIVBalanced1079 PaperIVBalanced1081 PaperIVBalanced1082

def table (r k a : E) (tag : Nat) : P := bit (index r k a) tag
def tableM (M : Model) (r k a : M.Num) (X : M.Str) : Prop := M.bit (indexM M r k a) X

def Triple (M : Model) (r k a b c : M.Num) (s : SEnv M) : Prop :=
  tableM M r k a (s 0) ∧ tableM M r k b (s 1) ∧ tableM M r k c (s 2)

def GateWF (M : Model) (r m : M.Num) (s : SEnv M) : Prop :=
  ∀ k,strict M k m→∃ a b c,M.le a r ∧ M.le b r ∧ M.le c r ∧ Triple M r k a b c s ∧
    ∀ a' b' c',M.le a' r→M.le b' r→M.le c' r→Triple M r k a' b' c' s→a'=a ∧ b'=b ∧ c'=c

def gateSlots (k t i j a b c : E) : P :=
  or (and (bit k 3)
    (or (and (eq t zero) (and (eq i a) (eq j b)))
      (and (eq t one) (and (eq i c) (eq j c)))))
    (and (PaperI.NativeFormula.not (bit k 3))
      (or (and (eq t zero) (and (eq i a) (eq j a)))
        (or (and (eq t one) (and (eq i b) (eq j b)))
          (and (eq t (numeral 2)) (and (eq i c) (eq j c))))))

def Slots (M : Model) (k t i j a b c : M.Num) (s : SEnv M) : Prop :=
  (M.bit k (s 3) ∧ ((t=M.zero ∧ i=a ∧ j=b) ∨ (t=M.one ∧ i=c ∧ j=c))) ∨
  (¬M.bit k (s 3) ∧ ((t=M.zero ∧ i=a ∧ j=a) ∨ (t=M.one ∧ i=b ∧ j=b) ∨
    (t=nv M 2 ∧ i=c ∧ j=c)))

def area (r m : E) : E := mul (mul (mul (numeral 3) m) (dim r)) (dim r)
def areaM (M : Model) (r m : M.Num) := M.mul (M.mul (M.mul (nv M 3) m) (suc M r)) (suc M r)

def gateEmitBit (u r m : E) : P :=
  or (eq u (area r m))
    (existsN m fun k=>and (lt k m) (existsN (numeral 2) fun t=>existsN r fun i=>existsN r fun j=>
      and (eq u (coefficient r k t i j))
        (existsN r fun a=>existsN r fun b=>existsN r fun c=>
          and (table r k a 0) (and (table r k b 1) (and (table r k c 2) (gateSlots k t i j a b c))))))

def GateMonomial (M : Model) (r m u : M.Num) (s : SEnv M) : Prop :=
  ∃ k,M.le k m ∧ strict M k m ∧ ∃ t,M.le t (nv M 2) ∧ ∃ i,M.le i r ∧ ∃ j,M.le j r ∧
    u=coeffM M r k t i j ∧ ∃ a,M.le a r ∧ ∃ b,M.le b r ∧ ∃ c,M.le c r ∧
      tableM M r k a (s 0) ∧ tableM M r k b (s 1) ∧ tableM M r k c (s 2) ∧ Slots M k t i j a b c s

def GateWord (M : Model) (r m : M.Num) (s : SEnv M) (I : M.Str) : Prop :=
  M.length I=suc M (areaM M r m) ∧ M.bit (areaM M r m) I ∧
    ∀ u,strict M u (suc M (areaM M r m))→
      (M.bit u I ↔ u=areaM M r m ∨ GateMonomial M r m u s)

theorem gateEmit_semantics (M : Model) (n : NEnv M) (s : SEnv M) :
    Eval M n s ((gateEmitBit (free 0) (free 1) (free 2)) 0) ↔
      n 0=areaM M (n 1) (n 2) ∨ GateMonomial M (n 1) (n 2) (n 0) s := by
  simp [gateEmitBit,gateSlots,GateMonomial,Slots,area,areaM,table,tableM,index,indexM,coefficient,coeffM,
    dim,strict,all,existsN,free,bit,eq,le,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,add,mul,one,zero,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic,suc,nv]

theorem gateWord_exists (M : Model) (HV : Satisfies M V0.Axiom) (n : NEnv M) (s : SEnv M) :
    ∃ I,GateWord M (n 0) (n 1) s I := by
  let F:=basic_facts M HV s
  let A:=areaM M (n 0) (n 1)
  let b:=suc M A
  obtain ⟨I,hI,h⟩:=comprehension_of_satisfies M HV ((gateEmitBit (free 0) (free 1) (free 2)) 0) n s b
  have hsem (u : M.Num) (hu : strict M u b) :
      M.bit u I ↔ u=A ∨ GateMonomial M (n 0) (n 1) u s :=
    (h u hu).trans (gateEmit_semantics M (push u n) s)
  have hmark:M.bit A I := (hsem _ ⟨le_suc F _ _ (le_refl F _),neq_suc_self F _⟩).mpr (Or.inl rfl)
  have hlen : M.length I=b := F.B7 _ _ hI (suc_le_of_strict F _ _ (F.L1 _ _ hmark))
  exact ⟨I,hlen,hmark,hsem⟩

theorem gate_address_bound (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k t i j : M.Num) (hk : strict M k m)
    (ht : M.le t (nv M 2)) (hi : M.le i r) (hj : M.le j r) :
    strict M (coeffM M r k t i j) (areaM M r m) := by
  let F:=basic_facts M HV s
  let D:=suc M r
  have h1 := rect_inside_general F HV s k k t (nv M 3) (le_refl F _) ((F.B11 _ _).mp ht)
  have h1' : strict M (M.add (M.mul (nv M 3) k) t) (M.mul (nv M 3) m) := by
    rw [mul_comm F HV s (nv M 3) k,mul_comm F HV s (nv M 3) m]
    exact strict_le_trans F HV s _ _ _ h1 (mul_mono F HV s _ _ _ (suc_le_of_strict F _ _ hk))
  have h2:=rect_inside_general F HV s _ _ i D (le_refl F (M.add (M.mul (nv M 3) k) t)) ((F.B11 _ _).mp hi)
  have h2' := strict_le_trans F HV s _ _ _ h2 (mul_mono F HV s _ _ D (suc_le_of_strict F _ _ h1'))
  have h3:=rect_inside_general F HV s _ _ j D
    (le_refl F (M.add (M.mul (M.add (M.mul (nv M 3) k) t) D) i)) ((F.B11 _ _).mp hj)
  exact strict_le_trans F HV s _ _ _ h3 (mul_mono F HV s _ _ D (suc_le_of_strict F _ _ h2'))

theorem gate_coefficient_iff (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k t i j : M.Num) (I : M.Str) (hI : GateWord M r m s I) (hk : strict M k m)
    (ht : M.le t (nv M 2)) (hi : M.le i r) (hj : M.le j r) :
    M.bit (coeffM M r k t i j) I ↔
      ∃ a b c,M.le a r ∧ M.le b r ∧ M.le c r ∧ Triple M r k a b c s ∧ Slots M k t i j a b c s := by
  let F:=basic_facts M HV s
  have hb:=gate_address_bound M HV s r m k t i j hk ht hi hj
  rw [hI.2.2 _ (strict_le_trans F HV s _ _ _ hb (le_suc F _ _ (le_refl F _)))]
  constructor
  · rintro (he|⟨k',_,hk',t',ht',i',hi',j',hj',he,a,ha,b,hb',c,hc,hA,hB,hC,hslot⟩)
    · exact False.elim (hb.2 he)
    · obtain ⟨rfl,rfl,rfl,rfl⟩:=outAddress_injective M HV s (suc M r) k k' t t' i i' j j' ht ht'
        ((F.B11 _ _).mp hi) ((F.B11 _ _).mp hi') ((F.B11 _ _).mp hj) ((F.B11 _ _).mp hj') he
      exact ⟨a,b,c,ha,hb',hc,⟨hA,hB,hC⟩,hslot⟩
  · rintro ⟨a,b,c,ha,hb',hc,⟨hA,hB,hC⟩,hslot⟩
    exact Or.inr ⟨k,hk.1,hk,t,ht,i,hi,j,hj,rfl,a,ha,b,hb',c,hc,hA,hB,hC,hslot⟩

theorem gate_at (M : Model) (HV : Satisfies M V0.Axiom) (s : SEnv M)
    (r m k t i j a b c : M.Num) (I : M.Str) (hI : GateWord M r m s I) (hWF : GateWF M r m s)
    (hk : strict M k m) (ht : M.le t (nv M 2)) (hi : M.le i r) (hj : M.le j r)
    (ha : M.le a r) (hb : M.le b r) (hc : M.le c r) (h : Triple M r k a b c s) :
    M.bit (coeffM M r k t i j) I ↔ Slots M k t i j a b c s := by
  obtain ⟨a',b',c',ha',hb',hc',h',hun⟩:=hWF k hk
  obtain ⟨hea,heb,hec⟩:=hun a b c ha hb hc h
  rw [gate_coefficient_iff M HV s r m k t i j I hI hk ht hi hj]
  constructor
  · rintro ⟨a,b,c,ha,hb,hc,h,hslot⟩
    obtain ⟨rfl,rfl,rfl⟩:=hun a b c ha hb hc h
    simpa [hea,heb,hec] using hslot
  · exact fun hs=>⟨a,b,c,ha,hb,hc,h,hs⟩

end ATG.PaperIVBalanced1083
