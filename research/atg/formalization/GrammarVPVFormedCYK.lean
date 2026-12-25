import GrammarVPVBoundedCompiler

/-! Concrete limited-recursion CN code for arbitrary CYK given the
projected terminal/binary rule relations. This is the actual complete
Boolean DP recurrence, not derivation search. -/
namespace ATG.GrammarVPVFormedCYK
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVLanguage ATG.GrammarVPVFormation ATG.GrammarVPVFormedPower
open ATG.GrammarVPVBoundedCompiler ATG.GrammarVPVAxiomSchemas
open ATG.GrammarRecords ATG.GrammarCYK ATG.GrammarArbitraryCYK ATG.NonstandardStrings
open ATG.CanonicalStrings ATG.MonotoneTV0
noncomputable section
set_option maxHeartbeats 2000000

def bEq {k : Nat} {ctx : Fin k→Ty} {s : Ty} (a b : CTerm k ctx s) : BFormula ctx := .atom (.equal a b)
def bLt {k : Nat} {ctx : Fin k→Ty} (a b : CTerm k ctx Ty.num) : BFormula ctx := .atom (clt a b)
def bBit {k : Nat} {ctx : Fin k→Ty} (a : CTerm k ctx Ty.num) (b : CTerm k ctx Ty.str) : BFormula ctx := .atom (.bit a b)
def suc {k : Nat} {ctx : Fin k→Ty} (a : CTerm k ctx Ty.num) := cplus a oT
def pair {k : Nat} {ctx : Fin k→Ty} (a b : CTerm k ctx Ty.num) :=
  cplus (cmul (cplus a b) (suc (cplus a b))) (cmul (cplus oT oT) b)
def idxT {k : Nat} {ctx : Fin k→Ty} (a b c : CTerm k ctx Ty.num) := pair (pair a b) c

def pairBase {k : Nat} {ctx : Fin k→Ty} (a b : Base ctx) : Base ctx :=
  .add (.mul (.add a b) (.add (.add a b) .one)) (.mul (.add .one .one) b)
def tableBound {k : Nat} {ctx : Fin k→Ty} (q n : Base ctx) : Base ctx :=
  .add (pairBase (pairBase q n) n) .one

theorem pairBase_value {k : Nat} {ctx : Fin k→Ty} (a b : Base ctx) (x : Env ctx) :
    (pairBase a b).op.run x=pairN (a.op.run x) (b.op.run x) := by
  rfl

theorem tableBound_value {k : Nat} {ctx : Fin k→Ty} (q n : Base ctx) (x : Env ctx) :
    (tableBound q n).op.run x=idx (q.op.run x) (n.op.run x) (n.op.run x)+1 := by rfl

theorem bEq_sat {k : Nat} {ctx : Fin k→Ty} {s : Ty} (a b : CTerm k ctx s) (x : Env ctx) :
    bsat x (bEq a b) ↔ eval x (realizeTerm a)=eval x (realizeTerm b) := by rfl
theorem bLt_sat {k : Nat} {ctx : Fin k→Ty} (a b : CTerm k ctx Ty.num) (x : Env ctx) :
    bsat x (bLt a b) ↔ (eval x (realizeTerm a) : Nat)<eval x (realizeTerm b) := sat_lt _ _ _
theorem bBit_sat {k : Nat} {ctx : Fin k→Ty} (a : CTerm k ctx Ty.num) (b : CTerm k ctx Ty.str) (x : Env ctx) :
    bsat x (bBit a b) ↔ rawBit (eval x (realizeTerm a)) (eval x (realizeTerm b)).val :=
  ATG.GrammarVPVBase.eval_bit _ _ _

abbrev Arg : Fin 5→Ty := ![Ty.num,Ty.num,Ty.str,Ty.str,Ty.str]
abbrev StageCtx := StepCtx Arg
abbrev BitCtx := prepend StageCtx
abbrev ACtx := prepend BitCtx
abbrev ICtx := prepend ACtx
abbrev JCtx := prepend ICtx
abbrev BCtx := prepend JCtx
abbrev CCtx := prepend BCtx
abbrev KCtx := prepend CCtx

-- JCtx: j,i,a,z,C,y,q,n,F,T,B.
def terminalCase : BFormula JCtx :=
  .and (bEq (.var 0) (suc (.var 1)))
    (BFormula.or
      (.and (bBit (.var 1) (.var 8)) (bBit (pair (.var 2) oT) (.var 9)))
      (.and (.neg (bBit (.var 1) (.var 8))) (bBit (pair (.var 2) zT) (.var 9))))

-- KCtx: k,c,b,j,i,a,z,C,y,q,n,F,T,B.
def splitCase : BFormula KCtx :=
  .and (bLt (.var 4) (.var 0))
    (.and (bLt (.var 0) (.var 3))
      (.and (bBit (idxT (.var 5) (.var 2) (.var 1)) (.var 13))
        (.and (bBit (idxT (.var 2) (.var 4) (.var 0)) (.var 7))
          (bBit (idxT (.var 1) (.var 0) (.var 3)) (.var 7)))))

def binaryCase : BFormula JCtx :=
  .ex (.sizeVar 6) (.ex (.sizeVar 7) (.ex (.add (.sizeVar 9) .one) splitCase))

def cellCase : BFormula JCtx :=
  .and (bLt (.var 1) (.var 0))
    (.and (bEq (.var 3) (idxT (.var 2) (.var 1) (.var 0)))
      (BFormula.or terminalCase binaryCase))

-- BitCtx: z,C,y,q,n,F,T,B.
def stagePredicate : BFormula BitCtx :=
  .ex (.sizeVar 3) (.ex (.add (.sizeVar 5) .one) (.ex (.add (.sizeVar 6) .one) cellCase))

def baseCode : Code 5 Arg Ty.str :=
  bcomp (.atom .falsum) .zero

def stepCode : Code 7 StageCtx Ty.str :=
  bcomp stagePredicate (tableBound (.sizeVar 2) (.sizeVar 3))

def recCode : Code 6 (prepend Arg) Ty.str :=
  .recursion baseCode stepCode (tableBound (.sizeVar 1) (.sizeVar 2))

def args (q n : Nat) (F T B : Str) : Env Arg :=
  fun i=>by
    refine Fin.cases ?_ (fun j=>?_) i
    · exact q
    · refine Fin.cases ?_ (fun j=>?_) j
      · exact n
      · refine Fin.cases ?_ (fun j=>?_) j
        · exact F
        · refine Fin.cases ?_ (fun j=>?_) j
          · exact T
          · refine Fin.cases ?_ (fun j=>Fin.elim0 j) j
            exact B

def stageTable (q n : Nat) (F T B : Str) (y : Nat) : Str :=
  (realizeCode recCode).run (extend y (args q n F T B))

def dpCondition (q n : Nat) (C F T B : Str) (a i j : Nat) : Prop :=
  i<j ∧
  ((j=i+1 ∧ ((rawBit i F.val ∧ rawBit (pairN a 1) T.val) ∨
      (¬rawBit i F.val ∧ rawBit (pairN a 0) T.val))) ∨
    (∃ b<q,∃ c<q,∃ k<n+1,i<k ∧ k<j ∧
      rawBit (idx a b c) B.val ∧ rawBit (idx b i k) C.val ∧ rawBit (idx c k j) C.val))

theorem stagePredicate_value (q n : Nat) (C F T B : Str) (y z : Nat) :
    bsat (extend z (extendSort Ty.str C (extend y (args q n F T B)))) stagePredicate ↔
    ∃ a<q,∃ i<n+1,∃ j<n+1,z=idx a i j ∧ dpCondition q n C F T B a i j := by
  simp only [stagePredicate,bsat,cellCase,bsat_or,bEq_sat,bLt_sat,bBit_sat,
    terminalCase,binaryCase,splitCase]
  change (∃ a<q,∃ i<n+1,∃ j<n+1,i<j ∧ z=idx a i j ∧
    ((j=i+1 ∧ ((rawBit i F.val ∧ rawBit (pairN a 1) T.val) ∨
      (¬rawBit i F.val ∧ rawBit (pairN a 0) T.val))) ∨
    (∃ b<q,∃ c<q,∃ k<n+1,i<k ∧ k<j ∧
      rawBit (idx a b c) B.val ∧ rawBit (idx b i k) C.val ∧ rawBit (idx c k j) C.val))) ↔ _
  unfold dpCondition
  apply exists_congr
  intro a
  apply and_congr_right
  intro ha
  apply exists_congr
  intro i
  apply and_congr_right
  intro hi
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  exact ⟨fun h=>⟨h.2.1,h.1,h.2.2⟩,fun h=>⟨h.2.1,h.1,h.2.2⟩⟩

theorem step_bit (q n : Nat) (C F T B : Str) (y z : Nat) :
    rawBit z ((realizeCode stepCode).run (extendSort Ty.str C (extend y (args q n F T B)))).val ↔
    z < idx q n n+1 ∧ ∃ a<q,∃ i<n+1,∃ j<n+1,z=idx a i j ∧ dpCondition q n C F T B a i j := by
  rw [stepCode,bcomp_bit,tableBound_value,stagePredicate_value]
  rfl

theorem step_length (q n : Nat) (C F T B : Str) (y : Nat) :
    ((realizeCode stepCode).run (extendSort Ty.str C (extend y (args q n F T B)))).val.length≤ idx q n n+1 := by
  exact bcomp_length _ _ _

theorem trunc_identity (s : Str) (t : Nat) (h : s.val.length≤t) : truncate s t=s := by
  apply Subtype.ext
  change trim (s.val.take t)=s.val
  rw [List.take_of_length_le h,trim_of_canon _ s.property]

theorem stage_zero (q n : Nat) (F T B : Str) : (stageTable q n F T B 0).val=[] := by
  change ((realizeCode baseCode).run (args q n F T B)).val=[]
  apply List.eq_nil_of_length_eq_zero
  exact Nat.eq_zero_of_le_zero (bcomp_length (.atom .falsum) .zero _)

theorem stage_succ (q n : Nat) (F T B : Str) (y : Nat) :
    stageTable q n F T B (y+1)=
      (realizeCode stepCode).run (extendSort Ty.str (stageTable q n F T B y) (extend y (args q n F T B))) := by
  have he := eq82 (realizeCode baseCode) (callH (realizeCode stepCode))
    (tableBound (.sizeVar 1) (.sizeVar 2)).op (args q n F T B) y
  change stageTable q n F T B (y+1)=truncate
    ((realizeCode stepCode).run (extendSort Ty.str (stageTable q n F T B y) (extend y (args q n F T B))))
    ((tableBound (.sizeVar 1) (.sizeVar 2)).op.run (extend y (args q n F T B))) at he
  rw [tableBound_value] at he
  exact he.trans (trunc_identity _ _ (step_length _ _ _ _ _ _ _))

theorem stage_recurrence (q n : Nat) (F T B : Str) (y a i j : Nat) (ha : a<q) (hi : i≤n) (hj : j≤n) :
    bitAt (stageTable q n F T B (y+1)).val a i j ↔
      dpCondition q n (stageTable q n F T B y) F T B a i j := by
  rw [stage_succ]
  change rawBit (idx a i j) _ ↔ _
  rw [step_bit]
  have hb : idx a i j < idx q n n+1 := by
    have h:=pair_monotone (pair_monotone (Nat.le_of_lt ha) hi) hj
    unfold idx
    omega
  constructor
  · rintro ⟨_,a',ha',i',hi',j',hj',hidx,hp⟩
    obtain ⟨hpair,rfl⟩ := pair_injective hidx
    obtain ⟨rfl,rfl⟩ := pair_injective hpair
    exact hp
  · intro h
    exact ⟨hb,a,ha,i,by omega,j,by omega,rfl,h⟩

theorem stage_correct_formed (q n : Nat) (F T B : Str) (rs : List Rule) (hF : n≤F.val.length)
    (hR : RuleRelation q rs T.val B.val) (hv : ∀ r∈rs,ValidRule q r)
    (y : Nat) :
    ∀ a<q,∀ i j,i<j→j≤n→j-i≤y→
      (bitAt (stageTable q n F T B y).val a i j ↔ Derive rs a (slice F.val i j)) := by
  induction y with
  | zero=>intro a ha i j hij hj hy;omega
  | succ y ih=>
    intro a ha i j hij hj hy
    rw [stage_recurrence _ _ _ _ _ _ _ _ _ ha (by omega) hj]
    unfold dpCondition
    constructor
    · rintro ⟨_,h|h⟩
      · obtain ⟨he,hbit⟩:=h
        subst j
        obtain ⟨b,hb,ht⟩:=(terminal_span_iff F.val T.val a i (by omega)).mp hbit
        exact hb.symm ▸ Derive.leaf ((hR.1 a ha b).mp ht)
      · obtain ⟨b,hb,c,hc,k,hk,hik,hkj,hr,hl,hh⟩:=h
        rw [slice_split _ _ k _ (by omega) (by omega)]
        exact Derive.branch ((hR.2 a ha b hb c hc).mp hr)
          ((ih b hb i k hik (by omega) (by omega)).mp hl)
          ((ih c hc k j hkj hj (by omega)).mp hh)
    · intro h
      refine ⟨hij,?_⟩
      rcases split_derive hij (hj.trans hF) h with ⟨he,b,hb,hr⟩|⟨b,c,k,hik,hkj,hr,hl,hh⟩
      · subst j
        exact Or.inl ⟨rfl,(terminal_span_iff F.val T.val a i (by omega)).mpr ⟨b,hb,(hR.1 a ha b).mpr hr⟩⟩
      · have hnames:=hv _ hr
        change a<q ∧ b<q ∧ c<q at hnames
        exact Or.inr ⟨b,hnames.2.1,c,hnames.2.2,k,by omega,hik,hkj,
          (hR.2 a ha b hnames.2.1 c hnames.2.2).mpr hr,
          (ih b hnames.2.1 i k hik (by omega) (by omega)).mpr hl,
          (ih c hnames.2.2 k j hkj hj (by omega)).mpr hh⟩

theorem full_root (q n : Nat) (F T B : Str) (rs : List Rule) (hq : 0<q) (hn : 0<n)
    (hF : n≤F.val.length) (hR : RuleRelation q rs T.val B.val) (hv : ∀ r∈rs,ValidRule q r) :
    bitAt (stageTable q n F T B n).val 0 0 n ↔ Derive rs 0 (F.val.take n) := by
  simpa [slice] using stage_correct_formed q n F T B rs hF hR hv n 0 hq 0 n hn (by omega) (by omega)

#print axioms pairBase_value
#print axioms tableBound_value
#print axioms bEq_sat
#print axioms bLt_sat
#print axioms bBit_sat
#print axioms stagePredicate_value
#print axioms step_bit
#print axioms step_length
#print axioms trunc_identity
#print axioms stage_zero
#print axioms stage_succ
#print axioms stage_recurrence
#print axioms stage_correct_formed
#print axioms full_root
end
end ATG.GrammarVPVFormedCYK
