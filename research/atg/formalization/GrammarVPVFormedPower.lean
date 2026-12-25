import GrammarVPVFormation

/-! Concrete genuine CN formation codes for the named marked and
power2Raw predicates. All searches are bounded by the original raw
string length (a literal old-language bound). -/
namespace ATG.GrammarVPVFormedPower
open ATG.GrammarVPVSorted ATG.GrammarVPVNamed ATG.GrammarVPVSchemes
open ATG.GrammarVPVLanguage ATG.GrammarVPVBase ATG.GrammarVPVAxiomSchemas
open ATG.GrammarVPVFormation ATG.GrammarVPVTheory
open ATG.NonstandardStrings ATG.PowerGrammarHorizon ATG.GrammarCYKAlgorithm
noncomputable section

def zT {k : Nat} {ctx : Fin k→Ty} : CTerm k ctx Ty.num := .app .zero Fin.elim0
def oT {k : Nat} {ctx : Fin k→Ty} : CTerm k ctx Ty.num := .app .one Fin.elim0
def cplus {k : Nat} {ctx : Fin k→Ty} (a b : CTerm k ctx Ty.num) : CTerm k ctx Ty.num := .app .plus ![a,b]
def cmul {k : Nat} {ctx : Fin k→Ty} (a b : CTerm k ctx Ty.num) : CTerm k ctx Ty.num := .app .times ![a,b]
def clen {k : Nat} {ctx : Fin k→Ty} (a : CTerm k ctx Ty.str) : CTerm k ctx Ty.num := .app .len ![a]
def cpd {k : Nat} {ctx : Fin k→Ty} (a : CTerm k ctx Ty.num) : CTerm k ctx Ty.num := .app .pd ![a]
def cneg {k : Nat} {ctx : Fin k→Ty} (p : CMatrix k ctx) : CMatrix k ctx := .impl p .falsum
def cand {k : Nat} {ctx : Fin k→Ty} (p q : CMatrix k ctx) : CMatrix k ctx :=
  cneg (.impl p (cneg q))
def clt {k : Nat} {ctx : Fin k→Ty} (a b : CTerm k ctx Ty.num) : CMatrix k ctx :=
  cand (.le a b) (cneg (.equal a b))

theorem sat_neg {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (p : CMatrix k ctx) :
    satisfies x (realizeMatrix (cneg p)) ↔ ¬satisfies x (realizeMatrix p) := by
  simp [cneg,realizeMatrix,satisfies]

theorem sat_and {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (p q : CMatrix k ctx) :
    satisfies x (realizeMatrix (cand p q)) ↔
      satisfies x (realizeMatrix p) ∧ satisfies x (realizeMatrix q) := by
  simp only [cand,cneg,realizeMatrix,satisfies]
  tauto

theorem sat_lt {k : Nat} {ctx : Fin k→Ty} (x : Env ctx) (a b : CTerm k ctx Ty.num) :
    satisfies x (realizeMatrix (clt a b)) ↔
      (eval x (realizeTerm a) : Nat)<eval x (realizeTerm b) := by
  rw [clt,sat_and,sat_neg]
  simp only [realizeMatrix,eval_le,satisfies]
  exact Nat.lt_iff_le_and_ne.symm

def below {k : Nat} {ctx : Fin k→Ty} (p : CMatrix (k+1) (prepend ctx))
    (t : Base ctx) (bound : CTerm k ctx Ty.num) : CMatrix k ctx :=
  clt (.app (.mini p t) CTerm.var) bound

theorem least_exists (t : Nat) (p : Nat→Prop) :
    least t p<t ↔ ∃ z<t,p z := by
  constructor
  · intro h; exact ⟨_,h,(least_spec t p 0).2.1 h⟩
  · rintro ⟨z,hz,hp⟩
    by_contra hh
    have hle := least_le t p
    have he : z<least t p := by omega
    exact (least_spec t p z).2.2 he hp

theorem sat_below {k : Nat} {ctx : Fin k→Ty}
    (p : CMatrix (k+1) (prepend ctx)) (t : Base ctx) (bound : CTerm k ctx Ty.num)
    (x : Env ctx) (ht : eval x (realizeTerm bound)=t.op.run x) :
    satisfies x (realizeMatrix (below p t bound)) ↔
      ∃ z < (t.op.run x : Nat),satisfies (extend z x) (realizeMatrix p) := by
  rw [below,sat_lt,ht]
  simp only [realizeTerm,realizeCode,eval,boundedMin,predicate]
  exact least_exists _ _

def decision {k : Nat} {ctx : Fin k→Ty} (p : CMatrix (k+1) (prepend ctx)) :
    Code k ctx Ty.num := .mini (cneg p) .one

theorem decision_one {k : Nat} {ctx : Fin k→Ty} (p : CMatrix (k+1) (prepend ctx))
    (x : Env ctx) : (realizeCode (decision p)).run x=(1:Nat) ↔
      satisfies (extend 0 x) (realizeMatrix p) := by
  change least 1 (fun z=>predicate (realizeMatrix (cneg p)) z x)=1 ↔ _
  have he:=least_exists 1 (fun z=>predicate (realizeMatrix (cneg p)) z x)
  have hl:=least_le 1 (fun z=>predicate (realizeMatrix (cneg p)) z x)
  constructor
  · intro h
    by_contra hf
    have hp : predicate (realizeMatrix (cneg p)) 0 x := (sat_neg _ _).mpr hf
    have hh := he.mpr ⟨0,by decide,hp⟩
    omega
  · intro hp
    by_contra hh
    have hlt : least 1 (fun z=>predicate (realizeMatrix (cneg p)) z x)<1 := by omega
    obtain ⟨z,hz,hn⟩:=he.mp hlt
    have hz' : z=0 := by omega
    subst z
    exact ((sat_neg _ _).mp hn) hp

abbrev Sctx : Fin 1→Ty := fun _=>Ty.str
abbrev Dctx := prepend Sctx
abbrev Uctx := prepend Dctx
abbrev Vctx := prepend Uctx

-- At top decision context Dctx the leading number variable is the
-- dummy minimization index. At Uctx the new index is d or i. At Vctx
-- the new index is the odd/divisibility witness.
def Fd : CTerm 2 Dctx Ty.str := .var 1
def Fu : CTerm 3 Uctx Ty.str := .var 2
def Fv : CTerm 4 Vctx Ty.str := .var 3
def nD : CTerm 2 Dctx Ty.num := cpd (clen Fd)
def nU : CTerm 3 Uctx Ty.num := cpd (clen Fu)
def nV : CTerm 4 Vctx Ty.num := cpd (clen Fv)

def markedForm : CMatrix 2 Dctx := clt zT (clen Fd)
def markedCode : Code 1 Sctx Ty.num := decision markedForm

theorem marked_code_correct (F : Str) :
    (realizeCode markedCode).run ![F]=marked.run ![F] := by
  have h:=decision_one markedForm ![F]
  rw [markedForm,sat_lt] at h
  change (realizeCode markedCode).run ![F]=(1:Nat) ↔ 0<F.val.length at h
  have hb : ((realizeCode markedCode).run ![F] : Nat)≤1 := least_le 1 _
  change (realizeCode markedCode).run ![F]=bnum (decide (0<F.val.length))
  by_cases hf : 0<F.val.length
  · rw [h.mpr hf]; simp [hf,bnum]
  · have hn : (show Nat from (realizeCode markedCode).run ![F])≠1 := fun h1=>hf (h.mp h1)
    have h0 : (realizeCode markedCode).run ![F]=(0:Nat) := Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_iff_le_and_ne.mpr ⟨hb,hn⟩))
    rw [h0]; simp [hf,bnum]

def oddForm : CMatrix 4 Vctx :=
  .equal (cplus (cplus (.var 0) (.var 0)) oT) (.var 1)
def divForm : CMatrix 4 Vctx :=
  .equal (cmul (.var 1) (.var 0)) nV

def oddU : CMatrix 3 Uctx := below oddForm (.sizeVar 2) (clen Fu)
def divU : CMatrix 3 Uctx := below divForm (.sizeVar 2) (clen Fu)
def badDiv : CMatrix 3 Uctx :=
  cand (cneg (.equal (.var 0) oT)) (cand oddU divU)

def badBit : CMatrix 3 Uctx := cand (cneg (.equal (.var 0) nU)) (.bit (.var 0) Fu)

def powerForm : CMatrix 2 Dctx :=
  cand (clt zT nD)
    (cand (cneg (below badDiv (.sizeVar 1) (clen Fd)))
      (cneg (below badBit (.sizeVar 1) (clen Fd))))

def powerCode : Code 1 Sctx Ty.num := decision powerForm

theorem oddU_truth (x : Env Uctx) :
    satisfies x (realizeMatrix oddU) ↔
      ∃ z < (x 2).val.length,z+z+1=(show Nat from x 0) := by
  rw [oddU,sat_below]
  · rfl
  · rfl

theorem divU_truth (x : Env Uctx) :
    satisfies x (realizeMatrix divU) ↔
      ∃ z < (x 2).val.length,(show Nat from x 0)*z=(x 2).val.length-1 := by
  rw [divU,sat_below]
  · rfl
  · rfl

theorem power_code_correct (F : Str) :
    (realizeCode powerCode).run ![F]=p2.run ![F] := by
  let n:=F.val.length-1
  let x : Env Dctx := extend 0 ![F]
  have he:=decision_one powerForm ![F]
  have hp : satisfies x (realizeMatrix powerForm) ↔
      (0<n ∧ (∀ d≤n,odd d→divides d n→d=1) ∧ ∀ i<n,¬rawBit i F.val) := by
    rw [powerForm,sat_and,sat_lt,sat_and,sat_neg,sat_neg]
    rw [sat_below badDiv (.sizeVar 1) (clen Fd) x rfl,
        sat_below badBit (.sizeVar 1) (clen Fd) x rfl]
    constructor
    · rintro ⟨hn,hdiv,hbit⟩
      have hn' : 0<n := hn
      have hlen : F.val.length=n+1 := by dsimp [n] at *; omega
      refine ⟨hn',?_,?_⟩
      · intro d hd ho hDv
        by_contra hne
        apply hdiv
        refine ⟨d,by change d<F.val.length; omega,?_⟩
        rw [badDiv,sat_and,sat_neg,sat_and,oddU_truth,divU_truth]
        change d≠1 ∧ (∃ z<F.val.length,z+z+1=d) ∧ (∃ z<F.val.length,d*z=n)
        obtain ⟨j,hj,he⟩:=ho
        obtain ⟨z,hz,hz'⟩:=hDv
        exact ⟨hne,⟨j,by omega,he⟩,⟨z,by omega,hz'⟩⟩
      · intro i hi hb
        apply hbit
        refine ⟨i,by change i<F.val.length; omega,?_⟩
        rw [badBit,sat_and,sat_neg]
        simp only [realizeMatrix,eval_bit,satisfies]
        change i≠n ∧ rawBit i F.val
        exact ⟨by omega,hb⟩
    · rintro ⟨hn,hdiv,hbit⟩
      have hlen : F.val.length=n+1 := by dsimp [n] at *; omega
      refine ⟨hn,?_,?_⟩
      · rintro ⟨d,hd,h⟩
        rw [badDiv,sat_and,sat_neg,sat_and,oddU_truth,divU_truth] at h
        change d≠1 ∧ (∃ z<F.val.length,z+z+1=d) ∧ (∃ z<F.val.length,d*z=n) at h
        obtain ⟨hne,⟨j,hj,hj'⟩,⟨z,hz,hz'⟩⟩:=h
        change d<F.val.length at hd
        have hd' : d≤n := Nat.le_of_lt_succ (show d<n+1 from by simpa only [hlen] using hd)
        have hjle : j≤d := by rw [← hj']; omega
        have hzle : z≤n := Nat.le_of_lt_succ (show z<n+1 from by simpa only [hlen] using hz)
        exact hne (hdiv d hd' ⟨j,hjle,hj'⟩ ⟨z,hzle,hz'⟩)
      · rintro ⟨i,hi,h⟩
        rw [badBit,sat_and,sat_neg] at h
        simp only [realizeMatrix,eval_bit,satisfies] at h
        change i≠n ∧ rawBit i F.val at h
        change i<F.val.length at hi
        have hil : i≤n := Nat.le_of_lt_succ (show i<n+1 from by simpa only [hlen] using hi)
        exact hbit i (Nat.lt_of_le_of_ne hil h.1) h.2
  have hdec : power2Raw F.val n=true ↔ satisfies x (realizeMatrix powerForm) := by
    rw [power2Raw_correct,P2Raw_standard,hp]
    constructor
    · rintro ⟨_,_,hn,hb⟩
      have h := (odd_divisor_characterization n).mpr hn
      exact ⟨h.1,h.2,hb⟩
    · rintro ⟨hn,hdiv,hb⟩
      obtain ⟨k,hk⟩ := (odd_divisor_characterization n).mp ⟨hn,hdiv⟩
      have hlen : F.val.length=n+1 := by dsimp [n] at *; omega
      have hne : F.val≠[] := by intro h; simp [h,n] at hn
      have hm := ATG.CanonicalStrings.last_bit_of_canon F.val F.property hne
      exact ⟨hlen,hm,⟨k,hk⟩,hb⟩
  have h1 : (realizeCode powerCode).run ![F]=(1:Nat) ↔ power2Raw F.val n=true :=
    he.trans hdec.symm
  have hb : ((realizeCode powerCode).run ![F] : Nat)≤1 := least_le 1 _
  change (realizeCode powerCode).run ![F]=bnum (power2Raw F.val n)
  cases hd : power2Raw F.val n
  · have hn : (realizeCode powerCode).run ![F]≠(1:Nat) := fun h=>by simpa [hd] using h1.mp h
    change (realizeCode powerCode).run ![F]=(0:Nat)
    exact Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ (Nat.lt_iff_le_and_ne.mpr ⟨hb,hn⟩))
  · exact h1.mpr hd

#print axioms sat_neg
#print axioms sat_and
#print axioms sat_lt
#print axioms least_exists
#print axioms sat_below
#print axioms decision_one
#print axioms marked_code_correct
#print axioms oddU_truth
#print axioms divU_truth
#print axioms power_code_correct
end
end ATG.GrammarVPVFormedPower
