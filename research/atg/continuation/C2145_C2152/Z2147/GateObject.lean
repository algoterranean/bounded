import Z2147base
namespace Z2147
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138
noncomputable section
set_option maxHeartbeats 5000000

def litMember {n:Nat} (mask:Term n) (v:Term n) (e:Bool) : Form n :=
  .eq (bitT mask (digitT e v)) C1

theorem literal_match_from_bit {n:Nat} {Γ:List (Form n)} (v A:Term n) (e:Bool)
    (h:Derives Γ (.eq (bitT A v) (cv e))) :
    Derives Γ (.eq (literalMatchAt (digitT e v) A) C1) := by
  have hlo := digit_low_at e (digitT e v) v (Derives.eqRefl _ : Derives Γ (.eq (digitT e v) (digitT e v)))
  have hhi := digit_half_at e (digitT e v) v (Derives.eqRefl _ : Derives Γ (.eq (digitT e v) (digitT e v)))
  have hb := eq_trans_obj (unary_congr_obj bit0Code _ _ (binary_congr_right .msp A _ _ hhi)) h
  have he := eqBit_congr_source _ _ _ _ hlo hb
  have hg := weak0 (eqBit_ground_source (n:=n) e e) (Γ:=Γ)
  have hh : (cv (e == e):Term n)=C1 := by cases e <;> rfl
  rw [hh] at hg
  exact eq_trans_obj he hg

theorem member_satisfies {n:Nat} {Γ:List (Form n)} (mask v A:Term n) (e:Bool)
    (hm:Derives Γ (litMember mask v e))
    (ha:Derives Γ (.eq (bitT A v) (cv e))) :
    Derives Γ (sat1F mask A) :=
 literal_to_satCode _ _ _ (mul_one_intro _ _ hm (literal_match_from_bit v A e ha))

def members {n:Nat} (mask:Term n) : List (Term n × Bool) → Form n
| []=>.eq C1 C1
| (v,e)::ls=>.and (litMember mask v e) (members mask ls)

theorem members_get {n:Nat} {Γ:List (Form n)} (mask:Term n) (ls:List (Term n×Bool))
    (v:Term n) (e:Bool) (hm:(v,e)∈ls) (h:Derives Γ (members mask ls)) :
    Derives Γ (litMember mask v e) := by
  induction ls with
  | nil=>simp at hm
  | cons l ls ih=>
    rcases List.mem_cons.mp hm with h0|h0
    · subst l
      exact Derives.andL h
    · exact ih h0 (Derives.andR h)

inductive GateClause where
| and0 | and1 | and2 | xor0 | xor1 | xor2 | xor3
deriving DecidableEq

def GateClause.isXor : GateClause→Bool
| .and0 | .and1 | .and2 => false
| _ => true

def GateClause.lits : GateClause → List (Fin 3 × Bool)
| .and0 => [(0,false),(1,false),(2,true)]
| .and1 => [(0,true),(2,false)]
| .and2 => [(1,true),(2,false)]
| .xor0 => [(0,true),(1,true),(2,false)]
| .xor1 => [(0,true),(1,false),(2,true)]
| .xor2 => [(0,false),(1,true),(2,true)]
| .xor3 => [(0,false),(1,false),(2,false)]

def GateClause.out (g:GateClause) (a b:Bool) : Bool :=
 if g.isXor then xor a b else a && b

def vals (a b c:Bool) : Fin 3→Bool :=
 Fin.cases a (Fin.cases b (fun _=>c))

def args3 {n:Nat} (x y z:Term n) : Fin 3→Term n :=
 Fin.cases x (Fin.cases y (fun _=>z))

def gateLits {n:Nat} (g:GateClause) (x y z:Term n) :=
 g.lits.map (fun l=>(args3 x y z l.1,l.2))

def gateTerm {n:Nat} (g:GateClause) (x y:Term n) : Term n :=
 if g.isXor then xorT x y else mulT x y

def gateEq {n:Nat} (g:GateClause) (x y z A:Term n) : Form n :=
 .eq (bitT A z) (gateTerm g (bitT A x) (bitT A y))

theorem gate_truth (g:GateClause) (a b c:Bool) (h:c=g.out a b) :
    g.lits.any (fun l=> vals a b c l.1 == l.2)=true := by
  cases g <;> cases a <;> cases b <;> cases c <;>
    simp_all [GateClause.lits,GateClause.isXor,GateClause.out,vals,Fin.cases] <;> decide

theorem gateTerm_ground {n:Nat} {Γ:List (Form n)} (g:GateClause) (x y:Term n) (a b:Bool)
    (ha:Derives Γ (.eq x (cv a))) (hb:Derives Γ (.eq y (cv b))) :
    Derives Γ (.eq (gateTerm g x y) (cv (g.out a b))) := by
  unfold gateTerm GateClause.out
  split
  · exact eq_trans_obj (unary_congr_obj bit0Code _ _ (eq_trans_obj (binary_congr_left .add _ _ _ ha) (binary_congr_right .add _ _ _ hb)))
      (weak0 (xor_ground_source a b))
  · exact eq_trans_obj (eq_trans_obj (binary_congr_left .mul _ _ _ ha) (binary_congr_right .mul _ _ _ hb))
      (weak0 (ground_mul_bits a b))

theorem cv_conflict {n:Nat} {Γ:List (Form n)} (a b:Bool)
    (h:a≠b) (e:Derives Γ (.eq (cv a) (cv b))) : Derives Γ .falsum := by
  cases a <;> cases b
  · exact False.elim (h rfl)
  · exact zero_one_false e
  · exact zero_one_false (eq_symm_object e)
  · exact False.elim (h rfl)

theorem gate_clause_branch {n:Nat} {Γ:List (Form n)} (g:GateClause)
    (x y z A mask:Term n) (a b c:Bool)
    (hA:Derives Γ (.eq (bitT A x) (cv a)))
    (hB:Derives Γ (.eq (bitT A y) (cv b)))
    (hC:Derives Γ (.eq (bitT A z) (cv c)))
    (hg:Derives Γ (gateEq g x y z A))
    (hm:Derives Γ (members mask (gateLits g x y z))) :
    Derives Γ (sat1F mask A) := by
  have he := eq_trans_obj (eq_symm_object hC) (eq_trans_obj hg (gateTerm_ground g _ _ a b hA hB))
  by_cases h:c=g.out a b
  · obtain ⟨l,hl,hv⟩:=List.any_eq_true.mp (gate_truth g a b c h)
    have hv' : vals a b c l.1=l.2:=beq_iff_eq.mp hv
    have hm' : (args3 x y z l.1,l.2)∈gateLits g x y z :=
      List.mem_map.mpr ⟨l,hl,rfl⟩
    have hlit := members_get mask _ _ _ hm' hm
    have hbit : Derives Γ (.eq (bitT A (args3 x y z l.1)) (cv (vals a b c l.1))) := by
      cases l.1 using Fin.cases with
      | zero=>exact hA
      | succ i=>cases i using Fin.cases with
        | zero=>exact hB
        | succ i=>exact hC
    rw [hv'] at hbit
    exact member_satisfies _ _ _ _ hlit hbit
  · exact Derives.falseE (cv_conflict c _ h he)

theorem split_bit {n:Nat} {Γ:List (Form n)} (t:Term n) (F:Form n)
    (h:Derives Γ (boolForm t))
    (branches:∀ b:Bool, Derives (.eq t (cv b)::Γ) F) : Derives Γ F :=
 Derives.orE h (branches false) (branches true)

def gateClauseF {n:Nat} (g:GateClause) (x y z A mask:Term n) : Form n :=
 .imp (.and (gateEq g x y z A) (members mask (gateLits g x y z))) (sat1F mask A)

theorem gate_clause_source {n:Nat} (g:GateClause) (x y z A mask:Term n) :
    Derives [] (gateClauseF g x y z A mask) := by
  apply Derives.impI
  let H : Form n := .and (gateEq g x y z A) (members mask (gateLits g x y z))
  have h:Derives [H] H:=Derives.hyp (by simp)
  apply split_bit (bitT A x) _ (weak0 (bit_boolean _))
  intro a
  apply split_bit (bitT A y) _ (weak0 (bit_boolean _))
  intro b
  apply split_bit (bitT A z) _ (weak0 (bit_boolean _))
  intro c
  exact gate_clause_branch g x y z A mask a b c
    (Derives.hyp (by simp)) (Derives.hyp (by simp)) (Derives.hyp (by simp))
    (wcons _ (wcons _ (wcons _ (Derives.andL h))))
    (wcons _ (wcons _ (wcons _ (Derives.andR h))))

def constantClauseF {n:Nat} (e:Bool) (z A mask:Term n) : Form n :=
 .imp (.and (.eq (bitT A z) (cv e)) (litMember mask z e)) (sat1F mask A)

theorem constant_clause_source {n:Nat} (e:Bool) (z A mask:Term n) :
    Derives [] (constantClauseF e z A mask) := by
 apply Derives.impI
 let H : Form n:=.and (.eq (bitT A z) (cv e)) (litMember mask z e)
 have h:Derives [H] H:=Derives.hyp (by simp)
 exact member_satisfies mask z A e (Derives.andR h) (Derives.andL h)

-- Original mask satisfaction transfers through exact agreement on its
-- actual extracted satisfying variable; no fixed paid witness index bound.
def rawAgreementF {n:Nat} (mask A B:Term n) : Form n :=
 let i := witScanT mask mask A
 .imp (.and (sat1F mask A) (.eq (bitT A (mspT i C1)) (bitT B (mspT i C1))))
       (sat1F mask B)

theorem raw_agreement_source {n:Nat} (mask A B:Term n) :
    Derives [] (rawAgreementF mask A B) := by
 apply Derives.impI
 let i:=witScanT mask mask A
 let H : Form n := .and (sat1F mask A) (.eq (bitT A (mspT i C1)) (bitT B (mspT i C1)))
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hsat:=satCode_extract mask A (Derives.andL h)
 have hbit:=literal_bit_of_sat i mask A hsat
 have hmatch:=literal_match_of_sat i mask A hsat
 have he:=eqBit_congr_source (unary bit0Code i) (bitT A (mspT i C1)) (unary bit0Code i) (bitT B (mspT i C1)) (Derives.eqRefl _) (Derives.andR h)
 have hm:=eq_trans_obj (eq_symm_object he) hmatch
 exact literal_to_satCode i mask B (mul_one_intro _ _ hbit hm)

theorem archived_gate_clause (g:GateClause) (x y z A mask:Term 5) :
    Archived.PrintedProvable (Archived.closeAll (gateClauseF g x y z A mask)) :=
 exact_archived_transfer _ (gate_clause_source g x y z A mask)

theorem archived_constant_clause (e:Bool) (z A mask:Term 3) :
    Archived.PrintedProvable (Archived.closeAll (constantClauseF e z A mask)) :=
 exact_archived_transfer _ (constant_clause_source e z A mask)

theorem archived_raw_agreement (mask A B:Term 3) :
    Archived.PrintedProvable (Archived.closeAll (rawAgreementF mask A B)) :=
 exact_archived_transfer _ (raw_agreement_source mask A B)

-- Actual indexed base-row coverage: one preserved raw slice or one
-- verified constant/AND/XOR template. Metadata is a separate helper.
def rawPrem {n:Nat} (mask old A B:Term n) : Form n :=
 let i:=witScanT old old A
 .and (.eq mask old)
   (.and (sat1F old A) (.eq (bitT A (mspT i C1)) (bitT B (mspT i C1))))

theorem rawPrem_source {n:Nat} (mask old A B:Term n) :
    Derives [] (.imp (rawPrem mask old A B) (sat1F mask B)) := by
  apply Derives.impI
  have h:Derives [rawPrem mask old A B] (rawPrem mask old A B):=Derives.hyp (by simp)
  have hs:=Derives.impE (weak0 (raw_agreement_source old A B)) (Derives.andR h)
  exact eq_trans_obj (binary_congr_left satCode _ _ B (Derives.andL h)) hs

def constPrem {n:Nat} (e:Bool) (z A mask:Term n) : Form n :=
 .and (.eq (bitT A z) (cv e)) (litMember mask z e)

def gatePrem {n:Nat} (g:GateClause) (x y z A mask:Term n) : Form n :=
 .and (gateEq g x y z A) (members mask (gateLits g x y z))

def allGateKinds : List GateClause :=
 [.and0,.and1,.and2,.xor0,.xor1,.xor2,.xor3]

def baseAlternatives {n:Nat} (mask old A B x y z:Term n) : List (Form n) :=
 rawPrem mask old A B :: constPrem false z B mask :: constPrem true z B mask ::
 allGateKinds.map (fun g=>gatePrem g x y z B mask)

def anyForm {n:Nat} : List (Form n)→Form n
| []=>.falsum
| f::fs=>.or f (anyForm fs)

theorem anyForm_use {n:Nat} {Γ:List (Form n)} (ls:List (Form n)) (F:Form n)
    (h:Derives Γ (anyForm ls)) (hs:∀ f∈ls,Derives [] (.imp f F)) : Derives Γ F := by
  induction ls generalizing Γ with
  | nil=>exact Derives.falseE h
  | cons f fs ih=>
    apply Derives.orE h
    · exact Derives.impE (weak0 (hs f (by simp))) (Derives.hyp (by simp))
    · exact ih (Γ:=_) (Derives.hyp (by simp)) (fun g hg=>hs g (by simp[hg]))

theorem base_alternatives_source {n:Nat} (mask old A B x y z:Term n) :
    Derives [] (.imp (anyForm (baseAlternatives mask old A B x y z)) (sat1F mask B)) := by
  apply Derives.impI
  apply anyForm_use (baseAlternatives mask old A B x y z) _
    (Derives.hyp (by simp))
  intro f hf
  simp only [baseAlternatives,List.mem_cons] at hf
  rcases hf with h|h|h|h
  · subst f; exact rawPrem_source mask old A B
  · subst f; exact constant_clause_source false z B mask
  · subst f; exact constant_clause_source true z B mask
  · obtain ⟨g,_,rfl⟩:=List.mem_map.mp h
    exact gate_clause_source g x y z B mask

def metaAt {n:Nat} (w info i k:Term n) : Term n :=
 sliceT w info (addT (mulT (succT C2) i) k)

-- Body uses the exact original paid base-word slice. Old prefix word
-- remains a literal separate array; helper metadata has three fields
-- per actual new base row, containing zero-based gate variable names.
def indexedCoverageBody {n:Nat} (bc w base oldW oldPack metaW info A B:Term n) : Form (n+1) :=
 let i : Term (n+1):=.var 0
 let m:=sliceT (weaken w) (weaken base) i
 let old:=sliceT (weaken oldW) (weaken oldPack) i
 let x:=metaAt (weaken metaW) (weaken info) i C0
 let y:=metaAt (weaken metaW) (weaken info) i C1
 let z:=metaAt (weaken metaW) (weaken info) i C2
 .imp (strictF i (lenT (weaken bc))) (anyForm (baseAlternatives m old (weaken A) (weaken B) x y z))

def numericBaseAll {n:Nat} (bc w base B:Term n) : Form n :=
 .all (.imp (strictF (.var 0) (lenT (weaken bc))) (sat1F (sliceT (weaken w) (weaken base) (.var 0)) (weaken B)))

theorem universal_up_at_var {n:Nat} {Γ:List (Form (n+1))} (p:Form (n+1))
    (h:Derives Γ (up (.all p))) : Derives Γ p := by
  have he:=Derives.allE (.var 0) h
  change Derives Γ (subst (plug (.var 0)) (subst (liftSub (shiftSub n)) p)) at he
  rw [subst_form_comp] at he
  have ht : (fun j=>substTerm (plug (.var 0 : Term (n+1))) (liftSub (shiftSub n) j))=Term.var := by
    funext j; cases j using Fin.cases
    · rfl
    · exact subst_weaken_term (.var 0) (.var _)
  rw [ht,subst_form_id] at he;exact he

theorem indexed_coverage_source {n:Nat} (bc w base oldW oldPack metaW info A B:Term n) :
    Derives [] (.imp (.all (indexedCoverageBody bc w base oldW oldPack metaW info A B))
        (numericBaseAll bc w base B)) := by
  apply Derives.impI
  apply Derives.allI
  apply Derives.impI
  let i:Term (n+1):=.var 0
  let L:=strictF i (lenT (weaken bc))
  let H : Form n:=.all (indexedCoverageBody bc w base oldW oldPack metaW info A B)
  let Γ:List (Form (n+1)):=[L,up H]
  have h:Derives Γ (up H):=Derives.hyp (by simp [Γ])
  have hlocal:=universal_up_at_var (indexedCoverageBody bc w base oldW oldPack metaW info A B) h
  have hi:Derives Γ L:=Derives.hyp (by simp [Γ])
  have hcase:=Derives.impE hlocal hi
  exact Derives.impE (weak0 (base_alternatives_source
    (sliceT (weaken w) (weaken base) i) (sliceT (weaken oldW) (weaken oldPack) i)
    (weaken A) (weaken B) (metaAt (weaken metaW) (weaken info) i C0)
    (metaAt (weaken metaW) (weaken info) i C1) (metaAt (weaken metaW) (weaken info) i C2))) hcase

theorem archived_indexed_coverage (bc w base oldW oldPack metaW info A B:Term 9) :
    Archived.PrintedProvable (Archived.closeAll (.imp (.all (indexedCoverageBody bc w base oldW oldPack metaW info A B))
        (numericBaseAll bc w base B))) :=
 exact_archived_transfer _ (indexed_coverage_source bc w base oldW oldPack metaW info A B)

#print axioms rawPrem_source
#print axioms anyForm_use
#print axioms base_alternatives_source
#print axioms universal_up_at_var
#print axioms indexed_coverage_source
#print axioms archived_indexed_coverage
#print axioms literal_match_from_bit
#print axioms member_satisfies
#print axioms members_get
#print axioms gate_truth
#print axioms gateTerm_ground
#print axioms cv_conflict
#print axioms gate_clause_branch
#print axioms split_bit
#print axioms gate_clause_source
#print axioms constant_clause_source
#print axioms raw_agreement_source
#print axioms archived_gate_clause
#print axioms archived_constant_clause
#print axioms archived_raw_agreement
end
end Z2147
