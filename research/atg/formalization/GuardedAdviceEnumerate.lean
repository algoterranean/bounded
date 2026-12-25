import GuardedAdviceFamily
import PaperIIIModSyntax
import TwoSortedProof

/-! Uniform enumeration of every bounded numeric choice, and an actual
literal residue-witness validator after the advice compiler. No advice
string is added as a free generator of the hull. -/
namespace ATG.GuardedAdviceEnumerate
open ATG.GuardedResourcePrograms ATG.GuardedAdviceEncoding ATG.GuardedAdvicePrograms
open ATG.GuardedGateCompiler ATG.GuardedAdviceFamily ATG.NonstandardStrings ATG.CanonicalStrings
open ATG.CoordinateResourcePrograms (Value getN getS getNS getSS numEnv strEnv Growth growth_const growth_add growth_mul growth_base)
open ATG.TwoSorted ATG.BoundedSelectorEval
open ATGPaperIIIModSyntax PaperI.Native PaperI.NativeFormula
noncomputable section

def choiceCount (k r : Nat) := (adviceWidth r)^k

def choiceEquiv (k r : Nat) : (Fin k→Fin (adviceWidth r)) ≃ Fin (choiceCount k r) :=
  (Fintype.equivFin _).trans (finCongr (by simp [choiceCount]))

def choiceAt (k r c j : Nat) : Nat :=
  if h : c<choiceCount k r then
    if hj:j<k then ((choiceEquiv k r).symm ⟨c,h⟩ ⟨j,hj⟩).val else 0
  else 0

theorem choiceAt_bound (k r c j : Nat) : choiceAt k r c j≤T r := by
  unfold choiceAt
  split
  · split
    · have h := ((choiceEquiv k r).symm ⟨c,by assumption⟩ ⟨j,by assumption⟩).isLt
      unfold adviceWidth at h
      omega
    · omega
  · omega

theorem choiceAt_complete (k r : Nat) (a : Nat→Nat) (ha : ∀ j<k,a j≤T r) :
    ∃ c<choiceCount k r,∀ j<k,choiceAt k r c j=a j := by
  let f : Fin k→Fin (adviceWidth r) := fun j=>⟨a j,by have h:=ha j j.isLt;unfold adviceWidth;omega⟩
  let u := choiceEquiv k r f
  refine ⟨u.val,u.isLt,?_⟩
  intro j hj
  simp only [choiceAt,dif_pos u.isLt,dif_pos hj]
  change ((choiceEquiv k r).symm u ⟨j,hj⟩).val=a j
  rw [show (choiceEquiv k r).symm u=f from (choiceEquiv k r).symm_apply_apply f]

theorem choiceCount_growth (r : Nat→Nat) (hr : ∀ n,r n≤n+2) (k : Nat) :
    Growth (fun n=>choiceCount k (r n)) := by
  have hr' : Growth r := ⟨1,fun n=>by simpa using hr n⟩
  have h : Growth (fun n=>adviceWidth (r n)) := by
    unfold adviceWidth T
    exact growth_add (growth_add (growth_const 1) (growth_mul (growth_const 24) hr')) (growth_const 1)
  induction k with
  | zero=>simpa [choiceCount] using growth_const 1
  | succ k ih=>
    simpa only [choiceCount,pow_succ] using growth_mul ih h

def enumerateFamily {m : Nat} {H r : Nat→Nat} {A : Type} {P : Nat→Bits→(Nat→Nat)×A→Prop}
    (F : Family m H P) (k : Nat) (hr : ∀ n,r n≤n+2) :
    Family m H (fun n X w=>∃ c<choiceCount k (r n),P n X (choiceAt k (r n) c,w)) :=
  (F.reindex (fun n (z : A×Nat)=> (choiceAt k (r n) z.2,z.1))).any
    (fun n=>choiceCount k (r n)) (choiceCount_growth r hr k)

/-- Literal check of complete modulo-q witness with final residue 0.
Only the previously checked bounded formula and actual output bit
are used. This code is compiled by the ordinary existing GProgram
compiler, then its packed advice readings are substituted uniformly. -/
def checkedFormula (q : Nat) : Formula :=
  .and (subBound (fun _=>.var 1) (fun j=>if j=0 then 0 else 1) (modFormula q))
    (.bit (.mul (.var 1) (natTerm q)) 1)

def checkedG (q : Nat) (t : AProgram) : GProgram :=
  .comp (checkedFormula q) (.consN rProg .nilN)
    (.consS dataProg (.consS (lower t) .nilS)) .one

theorem checkedG_correct (m q : Nat) (H : Nat→Nat) (n r k : Nat) (a : Nat→Nat) (X : Bits) (t : AProgram)
    (hq : 0<q) (hX : X.length=r) (ha : ∀ j<k,a j≤T r) (hk : support t≤k) :
    rawBit 0 (getS (run m H n (pack r k a X) (checkedG q t))) ↔
    ModLocal q r (trim X) (getS (runA m H n X a t)) ∧ rawBit (r*q) (getS (runA m H n X a t)) := by
  simp only [checkedG,run,rProg_run,dataProg_run _ _ _ _ _ _ _ hX,
    lower_correct m H n r k a X hX ha t hk,getS,getN,getNS,getSS,trim_bit]
  have hc := comp_bit (checkedFormula q) (numEnv (Value.nums [r]))
    (strEnv (Value.strs [trim X,getS (runA m H n X a t)])) 1 0 (by decide)
  refine hc.trans ?_
  unfold checkedFormula
  simp only [Eval,eval_subBound]
  have hn : subNEnv raw (push (0:Nat) (numEnv (Value.nums [r]))) (strEnv (Value.strs [trim X,getS (runA m H n X a t)])) (fun _=>NTerm.var 1)=fun _=>r := by
    funext i;rfl
  have hs : subSEnv raw (strEnv (Value.strs [trim X,getS (runA m H n X a t)]))
      (fun j=>if j=0 then 0 else 1)=fun j=>if j=0 then trim X else getS (runA m H n X a t) := by
    funext j
    by_cases h:j=0 <;> simp [subSEnv,h,strEnv,getSS]
  rw [hn,hs]
  change _ ∧ rawBit _ _ ↔ _
  have ht : evalTerm raw (push (0:Nat) (numEnv (Value.nums [r]))) (strEnv (Value.strs [trim X,getS (runA m H n X a t)])) (.mul (.var 1) (natTerm q))=r*q := by
    change r*(show Nat from evalTerm listModel _ _ (natTerm q))=r*q
    rw [eval_natTerm]
  rw [ht]
  exact and_congr (modFormula_semantics q r _ _ hq) Iff.rfl

/-- One actual candidate family's uniform parallel bounded-advice test. -/
def checkedAdviceFamily (m q : Nat) (H r : Nat→Nat) (hm : 0<m) (t : AProgram) (k : Nat)
    (hr : ∀ n,r n≤n+2) :
    Family m H (fun n X (_:Unit)=>∃ c<choiceCount k (r n),
      rawBit 0 (getS (run m H n (safeInput n (r n) k (choiceAt k (r n) c) X) (checkedG q t)))) :=
  enumerateFamily ((adviceFamily (r:=r) (programCompiler m H hm (checkedG q t)).str k).reindex
    (fun _ (z : (Nat→Nat)×Unit)=>(z.1,0))) k hr

theorem checkedAdviceFamily_exact (m q : Nat) (H r : Nat→Nat) (hm : 0<m) (hq : 0<q)
    (t : AProgram) (k : Nat) (hk : support t≤k) (hr : ∀ n,r n≤n+2)
    (n : Nat) (X : Bits) (hX : X.length=r n) (hp : packSize (r n) k≤n+2) :
    holds m (inputBits X) ((checkedAdviceFamily m q H r hm t k hr).gate n ()) ↔
      ∃ a : Nat→Nat, (∀ j<k,a j≤T (r n)) ∧
        ModLocal q (r n) (trim X) (getS (runA m H n X a t)) ∧
        rawBit (r n*q) (getS (runA m H n X a t)) := by
  rw [(checkedAdviceFamily m q H r hm t k hr).correct n X (hX ▸ hr n)]
  simp only [safeInput,if_pos hp]
  constructor
  · rintro ⟨c,hc,h⟩
    have ha := fun j (_:j<k)=>choiceAt_bound k (r n) c j
    exact ⟨choiceAt k (r n) c,ha,(checkedG_correct m q H n (r n) k _ X t hq hX ha hk).mp h⟩
  · rintro ⟨a,ha,h⟩
    obtain ⟨c,hc,he⟩ := choiceAt_complete k (r n) a ha
    have ha' := fun j (_:j<k)=>choiceAt_bound k (r n) c j
    have he' := finite_support m H n X (choiceAt k (r n) c) a t
      (fun j hj=>he j (hj.trans_le hk))
    refine ⟨c,hc,(checkedG_correct m q H n (r n) k _ X t hq hX ha' hk).mpr ?_⟩
    rwa [he']

#print axioms choiceAt_bound
#print axioms choiceAt_complete
#print axioms choiceCount_growth
#print axioms checkedG_correct
#print axioms checkedAdviceFamily_exact
end
end ATG.GuardedAdviceEnumerate
