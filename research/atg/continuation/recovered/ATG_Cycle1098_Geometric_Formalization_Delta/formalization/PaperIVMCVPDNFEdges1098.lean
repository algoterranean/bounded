import PaperIVMCVPEmitter1097
import PaperIIIMCVPDNF

namespace ATG.PaperIVMCVPDNFEdges1098
open ATG.TwoSorted FullFormula ATG.GuardedResourcePrograms
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIModSyntax ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIVBalanced1083 ATG.PaperIVBalanced1079 ATG.PaperIVMCVPEmitter1097 ATGPaperIIIMCVPDNF
set_option maxHeartbeats 4000000
set_option linter.unusedSimpArgs false

/-- The same four slots per wire are used independently in the rail
    and clause layers. Rails are negative 0 and positive 1.
    A driven wire's clauses are 00,01,10,11 in order.
    Undriven wires use singleton holding clauses 0 and 1. -/
def slotE (i:E)(j:Nat):E:=add (mul i (numeral 4)) (numeral j)
def slotM (M:Model)(i:M.Num)(j:Nat):M.Num:= M.add (M.mul i (nv M 4)) (nv M j)

def rowE (m z a b c:E):P :=
  and (table m z a 0) (and (table m z b 1) (table m z c 2))

def gateAE (u x a b c:E):P :=
  or (and (eq x (slotE c 0)) (or (eq u (slotE a 0)) (eq u (slotE b 0))))
  (or (and (eq x (slotE c 1)) (or (eq u (slotE a 0)) (eq u (slotE b 1))))
  (or (and (eq x (slotE c 2)) (or (eq u (slotE a 1)) (eq u (slotE b 0))))
      (and (eq x (slotE c 3)) (or (eq u (slotE a 1)) (eq u (slotE b 1))))))

def holdE (m u x c:E):P :=
  existsN m fun i=>and (PaperI.NativeFormula.not (eq i c))
    (or (and (eq u (slotE i 0)) (eq x (slotE i 0)))
        (and (eq u (slotE i 1)) (eq x (slotE i 1))))

def gateOE (z u x c:E):P :=
  or (and (eq u (slotE c 0)) (eq x (slotE c 0)))
  (or (and (eq u (slotE c 1)) (or (and (bit z 3) (eq x (slotE c 0)))
      (and (PaperI.NativeFormula.not (bit z 3)) (eq x (slotE c 1)))))
  (or (and (eq u (slotE c 2)) (or (and (bit z 3) (eq x (slotE c 0)))
      (and (PaperI.NativeFormula.not (bit z 3)) (eq x (slotE c 1)))))
      (and (eq u (slotE c 3)) (or (and (bit z 3) (eq x (slotE c 1)))
      (and (PaperI.NativeFormula.not (bit z 3)) (eq x (slotE c 0)))))))

def AFormula : Formula :=
  (and (lt (free 0) (free 4))
    (existsN (free 4) fun a=>existsN (free 4) fun b=>existsN (free 4) fun c=>
      and (rowE (free 4) (free 0) a b c)
        (or (gateAE (free 1) (free 2) a b c) (holdE (free 4) (free 1) (free 2) c)))) 0

def OFormula : Formula :=
  (and (lt (free 0) (free 4))
    (existsN (free 4) fun a=>existsN (free 4) fun b=>existsN (free 4) fun c=>
      and (rowE (free 4) (free 0) a b c)
        (or (gateOE (free 0) (free 1) (free 2) c) (holdE (free 4) (free 1) (free 2) c)))) 0

def GateA (M:Model)(u x a b c:M.Num):Prop :=
  (x=slotM M c 0∧(u=slotM M a 0∨u=slotM M b 0))∨
  (x=slotM M c 1∧(u=slotM M a 0∨u=slotM M b 1))∨
  (x=slotM M c 2∧(u=slotM M a 1∨u=slotM M b 0))∨
  (x=slotM M c 3∧(u=slotM M a 1∨u=slotM M b 1))

def Hold (M:Model)(m u x c:M.Num):Prop :=
  ∃ i,M.le i m∧i≠c∧((u=slotM M i 0∧x=slotM M i 0)∨(u=slotM M i 1∧x=slotM M i 1))

def GateO (M:Model)(q:SEnv M)(z u x c:M.Num):Prop :=
  (u=slotM M c 0∧x=slotM M c 0)∨
  (u=slotM M c 1∧((M.bit z (q 3)∧x=slotM M c 0)∨(¬M.bit z (q 3)∧x=slotM M c 1)))∨
  (u=slotM M c 2∧((M.bit z (q 3)∧x=slotM M c 0)∨(¬M.bit z (q 3)∧x=slotM M c 1)))∨
  (u=slotM M c 3∧((M.bit z (q 3)∧x=slotM M c 1)∨(¬M.bit z (q 3)∧x=slotM M c 0)))

theorem A_sem (M:Model)(n:NEnv M)(q:SEnv M)(z u x:M.Num):
    Edge M AFormula n q z u x↔strict M z (n 1) ∧
      ∃ a,M.le a (n 1)∧∃ b,M.le b (n 1)∧∃ c,M.le c (n 1)∧Triple M (n 1) z a b c q∧
       (GateA M u x a b c∨Hold M (n 1) u x c) :=by
  simp [Edge,AFormula,rowE,gateAE,holdE,slotE,slotM,GateA,Hold,Triple,table,tableM,index,indexM,dim,
    strict,existsN,free,bit,eq,le,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,add,mul,one,zero,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic,suc,nv]

theorem O_sem (M:Model)(n:NEnv M)(q:SEnv M)(z u x:M.Num):
    Edge M OFormula n q z u x↔strict M z (n 1) ∧
      ∃ a,M.le a (n 1)∧∃ b,M.le b (n 1)∧∃ c,M.le c (n 1)∧Triple M (n 1) z a b c q∧
       (GateO M q z u x c∨Hold M (n 1) u x c) :=by
  simp [Edge,OFormula,rowE,gateOE,holdE,slotE,slotM,GateO,Hold,Triple,table,tableM,index,indexM,dim,
    strict,existsN,free,bit,eq,le,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    PaperI.NativeFormula.not,add,mul,one,zero,succ,numeral,Eval,evalTerm,push,evalNatTerm_generic,suc,nv]

theorem A_exact (M:Model)(n:NEnv M)(q:SEnv M)(z u x a b c:M.Num)
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q):
    Edge M AFormula n q z u x↔GateA M u x a b c∨Hold M (n 1) u x c :=by
  rw [A_sem]
  obtain ⟨a',b',c',ha',hb',hc',hr',huniq⟩:=hWF z hz
  obtain ⟨ea,eb,ec⟩:=huniq a b c ha hb hc hr
  constructor
  · rintro ⟨_,d,hd,e,he,f,hf,hdf,h⟩
    obtain ⟨ed,ee,ef⟩:=huniq d e f hd he hf hdf
    simpa [ed,ee,ef,←ea,←eb,←ec] using h
  · exact fun h=>⟨hz,a,ha,b,hb,c,hc,hr,h⟩

theorem O_exact (M:Model)(n:NEnv M)(q:SEnv M)(z u x a b c:M.Num)
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q):
    Edge M OFormula n q z u x↔GateO M q z u x c∨Hold M (n 1) u x c :=by
  rw [O_sem]
  obtain ⟨a',b',c',ha',hb',hc',hr',huniq⟩:=hWF z hz
  obtain ⟨ea,eb,ec⟩:=huniq a b c ha hb hc hr
  constructor
  · rintro ⟨_,d,hd,e,he,f,hf,hdf,h⟩
    obtain ⟨ed,ee,ef⟩:=huniq d e f hd he hf hdf
    simpa [ef,←ec] using h
  · exact fun h=>⟨hz,a,ha,b,hb,c,hc,hr,h⟩

variable {M:Model} (HV:Satisfies M V0.Axiom) (q:SEnv M)
include HV q

theorem slot_unique (i k:M.Num)(j l:Nat)(hj:j<4)(hl:l<4)
    (h:slotM M i j=slotM M k l):i=k∧j=l:=by
  let F:=basic_facts M HV q
  have h' := rect_unique F HV q i k (nv M j) (nv M l) 4 (nv_strict F j 4 hj) (nv_strict F l 4 hl) h
  exact ⟨h'.1,by by_contra H;exact nv_ne F j l H h'.2⟩

theorem slot_eq_iff (i k:M.Num)(j l:Nat)(hj:j<4)(hl:l<4):
    slotM M i j=slotM M k l↔i=k∧j=l:=by
  constructor
  · exact slot_unique HV q i k j l hj hl
  · rintro ⟨rfl,rfl⟩;rfl

theorem slot_bound (m i:M.Num)(j:Nat)(hi:M.le i m)(hj:j<4):
    strict M (slotM M i j) (M.mul (suc M m) (nv M 4)):=by
  let F:=basic_facts M HV q
  exact strict_le_trans F HV q _ _ _
    (rect_inside_general F HV q i i (nv M j) (nv M 4) (le_refl F _) (nv_strict F j 4 hj))
    (mul_mono F HV q _ _ _ (suc_le_suc F _ _ hi))

/-- Literal edge interpretation for the four driven truth-table clauses. -/
theorem gateA_0 (u a b c:M.Num):
    GateA M u (slotM M c 0) a b c↔u=slotM M a 0∨u=slotM M b 0:=by
  simp [GateA,slot_eq_iff HV q]
theorem gateA_1 (u a b c:M.Num):
    GateA M u (slotM M c 1) a b c↔u=slotM M a 0∨u=slotM M b 1:=by
  simp [GateA,slot_eq_iff HV q]
theorem gateA_2 (u a b c:M.Num):
    GateA M u (slotM M c 2) a b c↔u=slotM M a 1∨u=slotM M b 0:=by
  simp [GateA,slot_eq_iff HV q]
theorem gateA_3 (u a b c:M.Num):
    GateA M u (slotM M c 3) a b c↔u=slotM M a 1∨u=slotM M b 1:=by
  simp [GateA,slot_eq_iff HV q]

theorem hold_driven_none (m u c:M.Num)(j:Nat)(hj:j<4):
    ¬Hold M m u (slotM M c j) c:=by
  rintro ⟨i,hi,hn,hh⟩
  rcases hh with ⟨_,he⟩|⟨_,he⟩
  · exact hn ((slot_unique HV q c i j 0 hj (by decide) he).1.symm)
  · exact hn ((slot_unique HV q c i j 1 hj (by decide) he).1.symm)

theorem hold_0 (m u i c:M.Num)(hi:M.le i m)(hn:i≠c):
    Hold M m u (slotM M i 0) c↔u=slotM M i 0:=by
  simp [Hold,slot_eq_iff HV q,hi,hn]
theorem hold_1 (m u i c:M.Num)(hi:M.le i m)(hn:i≠c):
    Hold M m u (slotM M i 1) c↔u=slotM M i 1:=by
  simp [Hold,slot_eq_iff HV q,hi,hn]

theorem gateA_undriven (u i a b c:M.Num)(j:Nat)(hj:j<4)(hn:i≠c):
    ¬GateA M u (slotM M i j) a b c:=by
  simp [GateA,slot_eq_iff HV q, hj,hn]

theorem gateO_undriven (z u i c:M.Num)(j:Nat)(hj:j<4)(hn:i≠c):
    ¬GateO M q z u (slotM M i j) c:=by
  simp [GateO,slot_eq_iff HV q,hj,hn]

theorem gateO_pos (z u c:M.Num):
    GateO M q z u (slotM M c 1) c↔
      (M.bit z (q 3)∧u=slotM M c 3)∨
      (¬M.bit z (q 3)∧(u=slotM M c 1∨u=slotM M c 2)):=by
  simp [GateO,slot_eq_iff HV q]
  tauto

theorem gateO_neg (z u c:M.Num):
    GateO M q z u (slotM M c 0) c↔
      (M.bit z (q 3)∧(u=slotM M c 0∨u=slotM M c 1∨u=slotM M c 2))∨
      (¬M.bit z (q 3)∧(u=slotM M c 0∨u=slotM M c 3)):=by
  simp [GateO,slot_eq_iff HV q]
  tauto

/-- Actual bounded DNF conjunction and disjunction. No supplied edge truth. -/
def Clause (M:Model)(n:NEnv M)(q:SEnv M)(z x:M.Num)(P:M.Num→Prop):Prop :=
  ∀ u,strict M u (n 0)→Edge M AFormula n q z u x→P u
def Step (M:Model)(n:NEnv M)(q:SEnv M)(z x:M.Num)(P:M.Num→Prop):Prop :=
  ∃ u,strict M u (n 0)∧Edge M OFormula n q z u x∧Clause M n q z u P

theorem clause_two (n:NEnv M)(z x v w:M.Num)(P:M.Num→Prop)
    (hv:strict M v (n 0))(hw:strict M w (n 0))
    (he:∀ u,Edge M AFormula n q z u x↔u=v∨u=w):
    Clause M n q z x P↔P v∧P w:=by
  unfold Clause
  constructor
  · intro h
    exact ⟨h v hv ((he v).mpr (Or.inl rfl)),h w hw ((he w).mpr (Or.inr rfl))⟩
  · rintro ⟨h1,h2⟩ u hu h
    rcases (he u).mp h with h'|h'
    · exact h' ▸ h1
    · exact h' ▸ h2

theorem clause_single (n:NEnv M)(z x v:M.Num)(P:M.Num→Prop)
    (hv:strict M v (n 0))
    (he:∀ u,Edge M AFormula n q z u x↔u=v):
    Clause M n q z x P↔P v:=by
  unfold Clause
  constructor
  · exact fun h=>h v hv ((he v).mpr rfl)
  · intro h u hu e
    exact ((he u).mp e) ▸ h

theorem clause_0 (n:NEnv M)(z a b c:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q):
    Clause M n q z (slotM M c 0) P↔P (slotM M a 0)∧P (slotM M b 0):=by
  apply clause_two HV q n z (slotM M c 0) (slotM M a 0) (slotM M b 0) P
  · rw [hg];exact slot_bound HV q _ _ _ ha (by decide)
  · rw [hg];exact slot_bound HV q _ _ _ hb (by decide)
  · intro u
    rw [A_exact M n q z u _ a b c hWF hz ha hb hc hr,gateA_0 HV q,
      iff_false_intro (hold_driven_none HV q (n 1) u c 0 (by decide)),or_false]

theorem clause_1 (n:NEnv M)(z a b c:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q):
    Clause M n q z (slotM M c 1) P↔P (slotM M a 0)∧P (slotM M b 1):=by
  apply clause_two HV q n z (slotM M c 1) (slotM M a 0) (slotM M b 1) P
  · rw [hg];exact slot_bound HV q _ _ _ ha (by decide)
  · rw [hg];exact slot_bound HV q _ _ _ hb (by decide)
  · intro u
    rw [A_exact M n q z u _ a b c hWF hz ha hb hc hr,gateA_1 HV q,
      iff_false_intro (hold_driven_none HV q (n 1) u c 1 (by decide)),or_false]

theorem clause_2 (n:NEnv M)(z a b c:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q):
    Clause M n q z (slotM M c 2) P↔P (slotM M a 1)∧P (slotM M b 0):=by
  apply clause_two HV q n z (slotM M c 2) (slotM M a 1) (slotM M b 0) P
  · rw [hg];exact slot_bound HV q _ _ _ ha (by decide)
  · rw [hg];exact slot_bound HV q _ _ _ hb (by decide)
  · intro u
    rw [A_exact M n q z u _ a b c hWF hz ha hb hc hr,gateA_2 HV q,
      iff_false_intro (hold_driven_none HV q (n 1) u c 2 (by decide)),or_false]

theorem clause_3 (n:NEnv M)(z a b c:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q):
    Clause M n q z (slotM M c 3) P↔P (slotM M a 1)∧P (slotM M b 1):=by
  apply clause_two HV q n z (slotM M c 3) (slotM M a 1) (slotM M b 1) P
  · rw [hg];exact slot_bound HV q _ _ _ ha (by decide)
  · rw [hg];exact slot_bound HV q _ _ _ hb (by decide)
  · intro u
    rw [A_exact M n q z u _ a b c hWF hz ha hb hc hr,gateA_3 HV q,
      iff_false_intro (hold_driven_none HV q (n 1) u c 3 (by decide)),or_false]

theorem clause_hold_0 (n:NEnv M)(z a b c i:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q)
    (hi:M.le i (n 1))(hn:i≠c):
    Clause M n q z (slotM M i 0) P↔P (slotM M i 0):=by
  apply clause_single HV q n z _ (slotM M i 0) P
  · rw [hg];exact slot_bound HV q _ _ _ hi (by decide)
  · intro u
    rw [A_exact M n q z u _ a b c hWF hz ha hb hc hr,
      iff_false_intro (gateA_undriven HV q u i a b c 0 (by decide) hn),false_or,hold_0 HV q _ _ _ _ hi hn]

theorem step_hold_0 (n:NEnv M)(z a b c i:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q)
    (hi:M.le i (n 1))(hn:i≠c):
    Step M n q z (slotM M i 0) P↔P (slotM M i 0):=by
  have he (u:M.Num):Edge M OFormula n q z u (slotM M i 0)↔u=slotM M i 0:=by
    rw [O_exact M n q z u _ a b c hWF hz ha hb hc hr,
      iff_false_intro (gateO_undriven HV q z u i c 0 (by decide) hn),false_or,hold_0 HV q _ _ _ _ hi hn]
  unfold Step
  constructor
  · rintro ⟨u,hu,he',hc'⟩
    have h := (he u).mp he'
    subst u
    exact (clause_hold_0 HV q n z a b c i P hg hWF hz ha hb hc hr hi hn).mp hc'
  · intro hp
    exact ⟨slotM M i 0,by rw [hg];exact slot_bound HV q _ _ _ hi (by decide),
      (he _).mpr rfl,(clause_hold_0 HV q n z a b c i P hg hWF hz ha hb hc hr hi hn).mpr hp⟩

theorem clause_hold_1 (n:NEnv M)(z a b c i:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q)
    (hi:M.le i (n 1))(hn:i≠c):
    Clause M n q z (slotM M i 1) P↔P (slotM M i 1):=by
  apply clause_single HV q n z _ (slotM M i 1) P
  · rw [hg];exact slot_bound HV q _ _ _ hi (by decide)
  · intro u
    rw [A_exact M n q z u _ a b c hWF hz ha hb hc hr,
      iff_false_intro (gateA_undriven HV q u i a b c 1 (by decide) hn),false_or,hold_1 HV q _ _ _ _ hi hn]

theorem step_hold_1 (n:NEnv M)(z a b c i:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q)
    (hi:M.le i (n 1))(hn:i≠c):
    Step M n q z (slotM M i 1) P↔P (slotM M i 1):=by
  have he (u:M.Num):Edge M OFormula n q z u (slotM M i 1)↔u=slotM M i 1:=by
    rw [O_exact M n q z u _ a b c hWF hz ha hb hc hr,
      iff_false_intro (gateO_undriven HV q z u i c 1 (by decide) hn),false_or,hold_1 HV q _ _ _ _ hi hn]
  unfold Step
  constructor
  · rintro ⟨u,hu,he',hc'⟩
    have h := (he u).mp he'
    subst u
    exact (clause_hold_1 HV q n z a b c i P hg hWF hz ha hb hc hr hi hn).mp hc'
  · intro hp
    exact ⟨slotM M i 1,by rw [hg];exact slot_bound HV q _ _ _ hi (by decide),
      (he _).mpr rfl,(clause_hold_1 HV q n z a b c i P hg hWF hz ha hb hc hr hi hn).mpr hp⟩

theorem step_pos (n:NEnv M)(z a b c:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q):
    Step M n q z (slotM M c 1) P↔
      (M.bit z (q 3)∧((P (slotM M a 1)∧P (slotM M b 1))))∨
      (¬M.bit z (q 3)∧((P (slotM M a 0)∧P (slotM M b 1))∨(P (slotM M a 1)∧P (slotM M b 0)))):=by
  have he (u:M.Num):Edge M OFormula n q z u (slotM M c 1)↔
      (M.bit z (q 3)∧(u=slotM M c 3))∨
      (¬M.bit z (q 3)∧(u=slotM M c 1∨u=slotM M c 2)):=by
    rw [O_exact M n q z u _ a b c hWF hz ha hb hc hr,
      iff_false_intro (hold_driven_none HV q (n 1) u c 1 (by decide)),or_false,gateO_pos HV q]
  have H (i:Nat)(hi:i<4):strict M (slotM M c i) (n 0):=by
    rw [hg];exact slot_bound HV q _ _ _ hc hi
  have C0:=clause_0 HV q n z a b c P hg hWF hz ha hb hc hr
  have C1:=clause_1 HV q n z a b c P hg hWF hz ha hb hc hr
  have C2:=clause_2 HV q n z a b c P hg hWF hz ha hb hc hr
  have C3:=clause_3 HV q n z a b c P hg hWF hz ha hb hc hr
  unfold Step
  constructor
  · rintro ⟨u,hu,ho,hcl⟩
    rcases (he u).mp ho with ⟨tag,ha'⟩|⟨tag,hx'⟩
    · subst u
      exact Or.inl ⟨tag,C3.mp hcl⟩
    · rcases hx' with hh1|hh2
      · subst u
        exact Or.inr ⟨tag,(Or.inl (C1.mp hcl))⟩
      · subst u
        exact Or.inr ⟨tag,(Or.inr (C2.mp hcl))⟩
  · rintro (⟨tag,ha'⟩|⟨tag,hx'⟩)
    · exact ⟨slotM M c 3,H 3 (by decide),(he _).mpr (Or.inl ⟨tag,rfl⟩),C3.mpr ha'⟩
    · rcases hx' with hh1|hh2
      · exact ⟨slotM M c 1,H 1 (by decide),(he _).mpr (Or.inr ⟨tag,(Or.inl rfl)⟩),C1.mpr hh1⟩
      · exact ⟨slotM M c 2,H 2 (by decide),(he _).mpr (Or.inr ⟨tag,(Or.inr rfl)⟩),C2.mpr hh2⟩

theorem step_neg (n:NEnv M)(z a b c:M.Num)(P:M.Num→Prop)
    (hg:n 0=M.mul (suc M (n 1)) (nv M 4))
    (hWF:GateWF M (n 1) (n 1) q)(hz:strict M z (n 1))
    (ha:M.le a (n 1))(hb:M.le b (n 1))(hc:M.le c (n 1))(hr:Triple M (n 1) z a b c q):
    Step M n q z (slotM M c 0) P↔
      (M.bit z (q 3)∧((P (slotM M a 0)∧P (slotM M b 0))∨(P (slotM M a 0)∧P (slotM M b 1))∨(P (slotM M a 1)∧P (slotM M b 0))))∨
      (¬M.bit z (q 3)∧((P (slotM M a 0)∧P (slotM M b 0))∨(P (slotM M a 1)∧P (slotM M b 1)))):=by
  have he (u:M.Num):Edge M OFormula n q z u (slotM M c 0)↔
      (M.bit z (q 3)∧(u=slotM M c 0∨u=slotM M c 1∨u=slotM M c 2))∨
      (¬M.bit z (q 3)∧(u=slotM M c 0∨u=slotM M c 3)):=by
    rw [O_exact M n q z u _ a b c hWF hz ha hb hc hr,
      iff_false_intro (hold_driven_none HV q (n 1) u c 0 (by decide)),or_false,gateO_neg HV q]
  have H (i:Nat)(hi:i<4):strict M (slotM M c i) (n 0):=by
    rw [hg];exact slot_bound HV q _ _ _ hc hi
  have C0:=clause_0 HV q n z a b c P hg hWF hz ha hb hc hr
  have C1:=clause_1 HV q n z a b c P hg hWF hz ha hb hc hr
  have C2:=clause_2 HV q n z a b c P hg hWF hz ha hb hc hr
  have C3:=clause_3 HV q n z a b c P hg hWF hz ha hb hc hr
  unfold Step
  constructor
  · rintro ⟨u,hu,ho,hcl⟩
    rcases (he u).mp ho with ⟨tag,ha'⟩|⟨tag,hx'⟩
    · rcases ha' with hh0|hh1|hh2
      · subst u
        exact Or.inl ⟨tag,(Or.inl (C0.mp hcl))⟩
      · subst u
        exact Or.inl ⟨tag,(Or.inr (Or.inl (C1.mp hcl)))⟩
      · subst u
        exact Or.inl ⟨tag,(Or.inr (Or.inr (C2.mp hcl)))⟩
    · rcases hx' with hh0|hh3
      · subst u
        exact Or.inr ⟨tag,(Or.inl (C0.mp hcl))⟩
      · subst u
        exact Or.inr ⟨tag,(Or.inr (C3.mp hcl))⟩
  · rintro (⟨tag,ha'⟩|⟨tag,hx'⟩)
    · rcases ha' with hh0|hh1|hh2
      · exact ⟨slotM M c 0,H 0 (by decide),(he _).mpr (Or.inl ⟨tag,(Or.inl rfl)⟩),C0.mpr hh0⟩
      · exact ⟨slotM M c 1,H 1 (by decide),(he _).mpr (Or.inl ⟨tag,(Or.inr (Or.inl rfl))⟩),C1.mpr hh1⟩
      · exact ⟨slotM M c 2,H 2 (by decide),(he _).mpr (Or.inl ⟨tag,(Or.inr (Or.inr rfl))⟩),C2.mpr hh2⟩
    · rcases hx' with hh0|hh3
      · exact ⟨slotM M c 0,H 0 (by decide),(he _).mpr (Or.inr ⟨tag,(Or.inl rfl)⟩),C0.mpr hh0⟩
      · exact ⟨slotM M c 3,H 3 (by decide),(he _).mpr (Or.inr ⟨tag,(Or.inr rfl)⟩),C3.mpr hh3⟩

#print axioms A_sem
#print axioms O_sem
#print axioms A_exact
#print axioms O_exact
end ATG.PaperIVMCVPDNFEdges1098
