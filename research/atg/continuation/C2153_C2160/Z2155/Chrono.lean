import History
namespace Z2155
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146
open Z2147
noncomputable section
set_option maxHeartbeats 6000000

theorem gateTerm_congr {n:Nat} {Γ:List (Form n)} (g:GateClause) (x y x' y':Term n)
 (hx:Derives Γ (.eq x x')) (hy:Derives Γ (.eq y y')) :
 Derives Γ (.eq (gateTerm g x y) (gateTerm g x' y')) := by
 unfold gateTerm
 split
 · exact unary_congr_obj bit0Code _ _ (eq_trans_obj (binary_congr_left .add _ _ _ hx) (binary_congr_right .add _ _ _ hy))
 · exact eq_trans_obj (binary_congr_left .mul _ _ _ hx) (binary_congr_right .mul _ _ _ hy)

theorem gate_transition_source {n:Nat} (g:GateClause) (x y z pre post:Term n) :
 Derives [] (.imp
   (.and (.eq (bitT post z) (gateTerm g (bitT pre x) (bitT pre y)))
     (.and (.eq (bitT post x) (bitT pre x)) (.eq (bitT post y) (bitT pre y))))
   (gateEq g x y z post)) := by
 apply Derives.impI
 let H:Form n:=.and (.eq (bitT post z) (gateTerm g (bitT pre x) (bitT pre y)))
     (.and (.eq (bitT post x) (bitT pre x)) (.eq (bitT post y) (bitT pre y)))
 have h:Derives [H] H:=Derives.hyp (by simp)
 exact eq_trans_obj (Derives.andL h) (eq_symm_object (gateTerm_congr g _ _ _ _ (Derives.andL (Derives.andR h)) (Derives.andR (Derives.andR h))))

def gateHistoryPrem {n:Nat} (g:GateClause) (c w pack s x y z mask:Term n) : Form n :=
 .and (.le s (lenT c))
   (.and (gatePrem g x y z (stateAt w pack s) mask)
     (.and (persistAll c w pack s x)
       (.and (persistAll c w pack s y) (persistAll c w pack s z))))

theorem gateHistory_source {n:Nat} (g:GateClause) (c w pack s x y z mask:Term n) :
 Derives [] (.imp (gateHistoryPrem g c w pack s x y z mask)
   (gatePrem g x y z (stateAt w pack (lenT c)) mask)) := by
 apply Derives.impI
 let H:=gateHistoryPrem g c w pack s x y z mask
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hs:=Derives.andL h
 have hg:=Derives.andL (Derives.andR h)
 have hx:=Derives.impE (weak0 (persist_final c w pack s x))
   (Derives.andI (Derives.andL (Derives.andR (Derives.andR h))) hs)
 have hy:=Derives.impE (weak0 (persist_final c w pack s y))
   (Derives.andI (Derives.andL (Derives.andR (Derives.andR (Derives.andR h)))) hs)
 have hz:=Derives.impE (weak0 (persist_final c w pack s z))
   (Derives.andI (Derives.andR (Derives.andR (Derives.andR (Derives.andR h)))) hs)
 have hgate:=eq_trans_obj hz (eq_trans_obj (Derives.andL hg)
    (eq_symm_object (gateTerm_congr g _ _ _ _ hx hy)))
 exact Derives.andI hgate (Derives.andR hg)

def constHistoryPrem {n:Nat} (e:Bool) (c w pack s z mask:Term n) : Form n :=
 .and (.le s (lenT c)) (.and (constPrem e z (stateAt w pack s) mask) (persistAll c w pack s z))

theorem constHistory_source {n:Nat} (e:Bool) (c w pack s z mask:Term n) :
 Derives [] (.imp (constHistoryPrem e c w pack s z mask)
   (constPrem e z (stateAt w pack (lenT c)) mask)) := by
 apply Derives.impI
 let H:=constHistoryPrem e c w pack s z mask
 have h:Derives [H] H:=Derives.hyp (by simp)
 have hz:=Derives.impE (weak0 (persist_final c w pack s z))
   (Derives.andI (Derives.andR (Derives.andR h)) (Derives.andL h))
 have hg:=Derives.andL (Derives.andR h)
 exact Derives.andI (eq_trans_obj hz (Derives.andL hg)) (Derives.andR hg)

def rawHistoryPrem {n:Nat} (c w pack mask old:Term n) : Form n :=
 let A:=stateAt w pack C0
 let i:=witScanT old old A
 .and (.eq mask old) (.and (sat1F old A) (persistAll c w pack C0 (mspT i C1)))

theorem rawHistory_source {n:Nat} (c w pack mask old:Term n) :
 Derives [] (.imp (rawHistoryPrem c w pack mask old)
   (rawPrem mask old (stateAt w pack C0) (stateAt w pack (lenT c)))) := by
 apply Derives.impI
 let H:=rawHistoryPrem c w pack mask old
 have h:Derives [H] H:=Derives.hyp (by simp)
 let A:=stateAt w pack C0
 let i:=witScanT old old A
 have hi:=Derives.impE (weak0 (persist_final c w pack C0 (mspT i C1)))
    (Derives.andI (Derives.andR (Derives.andR h)) (weak0 (zero_le_term _)))
 exact Derives.andI (Derives.andL h) (Derives.andI (Derives.andL (Derives.andR h)) (eq_symm_object hi))

def chronoCases {n:Nat} (c w pack s mask old x y z:Term n) : List (Form n) :=
 rawHistoryPrem c w pack mask old :: constHistoryPrem false c w pack s z mask ::
 constHistoryPrem true c w pack s z mask ::
 allGateKinds.map (fun g=>gateHistoryPrem g c w pack s x y z mask)

theorem chronoCases_source {n:Nat} (c w pack s mask old x y z:Term n) :
 Derives [] (.imp (anyForm (chronoCases c w pack s mask old x y z))
   (sat1F mask (stateAt w pack (lenT c)))) := by
 apply Derives.impI
 apply anyForm_use (chronoCases c w pack s mask old x y z) _ (Derives.hyp (by simp))
 intro f hf
 simp only [chronoCases,List.mem_cons] at hf
 rcases hf with h|h|h|h
 · subst f;apply Derives.impI
   exact Derives.impE (weak0 (rawPrem_source mask old (stateAt w pack C0) (stateAt w pack (lenT c))))
     (Derives.impE (weak0 (rawHistory_source c w pack mask old)) (Derives.hyp (by simp)))
 · subst f;apply Derives.impI
   exact Derives.impE (weak0 (constant_clause_source false z (stateAt w pack (lenT c)) mask))
     (Derives.impE (weak0 (constHistory_source false c w pack s z mask)) (Derives.hyp (by simp)))
 · subst f;apply Derives.impI
   exact Derives.impE (weak0 (constant_clause_source true z (stateAt w pack (lenT c)) mask))
     (Derives.impE (weak0 (constHistory_source true c w pack s z mask)) (Derives.hyp (by simp)))
 · obtain ⟨g,_,rfl⟩:=List.mem_map.mp h;apply Derives.impI
   exact Derives.impE (weak0 (gate_clause_source g x y z (stateAt w pack (lenT c)) mask))
     (Derives.impE (weak0 (gateHistory_source g c w pack s x y z mask)) (Derives.hyp (by simp)))

def info4 {n:Nat} (w info j k:Term n) : Term n :=
 sliceT w info (addT (mulT (succT (succT C2)) j) k)

def chronoCoverageBody {n:Nat} (bc w base oldW oldPack iw info c hw hist:Term n) : Form (n+1) :=
 let j:Term (n+1):=.var 0
 let m:=sliceT (weaken w) (weaken base) j
 let old:=sliceT (weaken oldW) (weaken oldPack) j
 let s:=info4 (weaken iw) (weaken info) j C0
 let x:=info4 (weaken iw) (weaken info) j C1
 let y:=info4 (weaken iw) (weaken info) j C2
 let z:=info4 (weaken iw) (weaken info) j (succT C2)
 .imp (strictF j (lenT (weaken bc))) (anyForm (chronoCases
   (weaken c) (weaken hw) (weaken hist) s m old x y z))

def chronoCoverage {n:Nat} (bc w base oldW oldPack iw info c hw hist:Term n):Form n :=
 .all (chronoCoverageBody bc w base oldW oldPack iw info c hw hist)

theorem chrono_base_all {n:Nat} (bc w base oldW oldPack iw info c hw hist:Term n) :
 Derives [] (.imp (chronoCoverage bc w base oldW oldPack iw info c hw hist)
   (D2146.numericBaseAll bc w base (stateAt hw hist (lenT c)))) := by
 apply Derives.impI;apply Derives.allI;apply Derives.impI
 let j:Term (n+1):=.var 0
 let L:=strictF j (lenT (weaken bc))
 let H:=chronoCoverage bc w base oldW oldPack iw info c hw hist
 let Γ:List (Form (n+1)):=[L,up H]
 have hh:Derives Γ (up H):=Derives.hyp (by simp [Γ])
 have hc:=universal_up_at_var (chronoCoverageBody bc w base oldW oldPack iw info c hw hist) hh
 have hl:Derives Γ L:=Derives.hyp (by simp [Γ])
 have h:=Derives.impE hc hl
 have hs:=Derives.impE (weak0 (chronoCases_source (weaken c) (weaken hw) (weaken hist)
   (info4 (weaken iw) (weaken info) j C0) (sliceT (weaken w) (weaken base) j)
   (sliceT (weaken oldW) (weaken oldPack) j)
   (info4 (weaken iw) (weaken info) j C1) (info4 (weaken iw) (weaken info) j C2)
   (info4 (weaken iw) (weaken info) j (succT C2)))) h
 have he : weaken (stateAt hw hist (lenT c)) = stateAt (weaken hw) (weaken hist) (lenT (weaken c)) := by
   rw [←subst_shift_weaken]; unfold stateAt
   simp only [subst_slice_at,subst_lenT,subst_shift_weaken]
 rw [he]; exact hs

theorem archived_chrono_base_all (bc w base oldW oldPack iw info c hw hist:Term 10) :
 Archived.PrintedProvable (Archived.closeAll (.imp (chronoCoverage bc w base oldW oldPack iw info c hw hist)
   (D2146.numericBaseAll bc w base (stateAt hw hist (lenT c))))) :=
 exact_archived_transfer _ (chrono_base_all bc w base oldW oldPack iw info c hw hist)

-- One global chronological certificate, indexed by each variable's
-- actual creation row, is enough for all clause-specific start rows.
def bornBefore {n:Nat} (bw births i s:Term n) : Form n :=
 .le (sliceT bw births i) s

def gateBirthPrem {n:Nat} (g:GateClause) (c w pack bw births s x y z mask:Term n) : Form n :=
 .and (.le s (lenT c))
   (.and (gatePrem g x y z (stateAt w pack s) mask)
     (.and (bornBefore bw births x s) (.and (bornBefore bw births y s) (bornBefore bw births z s))))

def constBirthPrem {n:Nat} (e:Bool) (c w pack bw births s z mask:Term n) : Form n :=
 .and (.le s (lenT c)) (.and (constPrem e z (stateAt w pack s) mask) (bornBefore bw births z s))

def rawBirthPrem {n:Nat} (w pack bw births mask old:Term n) : Form n :=
 let A:=stateAt w pack C0
 .and (.eq mask old) (.and (sat1F old A) (bornBefore bw births (mspT (witScanT old old A) C1) C0))

theorem gateBirth_source {n:Nat} (g:GateClause) (c w pack bw births s x y z mask:Term n) :
 Derives [birthAll c w pack bw births] (.imp (gateBirthPrem g c w pack bw births s x y z mask)
   (gateHistoryPrem g c w pack s x y z mask)) := by
 apply Derives.impI
 let H:=gateBirthPrem g c w pack bw births s x y z mask
 let Γ:List (Form n):=[H,birthAll c w pack bw births]
 have h:Derives Γ H:=Derives.hyp (by simp [Γ])
 have hb:Derives Γ (birthAll c w pack bw births):=Derives.hyp (by simp [Γ])
 have hx:=Derives.impE (weak0 (birth_preserves_after c w pack bw births s x))
   (Derives.andI hb (Derives.andL (Derives.andR (Derives.andR h))))
 have hy:=Derives.impE (weak0 (birth_preserves_after c w pack bw births s y))
   (Derives.andI hb (Derives.andL (Derives.andR (Derives.andR (Derives.andR h)))))
 have hz:=Derives.impE (weak0 (birth_preserves_after c w pack bw births s z))
   (Derives.andI hb (Derives.andR (Derives.andR (Derives.andR (Derives.andR h)))))
 exact Derives.andI (Derives.andL h) (Derives.andI (Derives.andL (Derives.andR h))
   (Derives.andI hx (Derives.andI hy hz)))

theorem constBirth_source {n:Nat} (e:Bool) (c w pack bw births s z mask:Term n) :
 Derives [birthAll c w pack bw births] (.imp (constBirthPrem e c w pack bw births s z mask)
   (constHistoryPrem e c w pack s z mask)) := by
 apply Derives.impI
 let H:=constBirthPrem e c w pack bw births s z mask
 let Γ:List (Form n):=[H,birthAll c w pack bw births]
 have h:Derives Γ H:=Derives.hyp (by simp [Γ])
 have hb:Derives Γ (birthAll c w pack bw births):=Derives.hyp (by simp [Γ])
 have hz:=Derives.impE (weak0 (birth_preserves_after c w pack bw births s z))
   (Derives.andI hb (Derives.andR (Derives.andR h)))
 exact Derives.andI (Derives.andL h) (Derives.andI (Derives.andL (Derives.andR h)) hz)

theorem rawBirth_source {n:Nat} (c w pack bw births mask old:Term n) :
 Derives [birthAll c w pack bw births] (.imp (rawBirthPrem w pack bw births mask old)
   (rawHistoryPrem c w pack mask old)) := by
 apply Derives.impI
 let H:=rawBirthPrem w pack bw births mask old
 let Γ:List (Form n):=[H,birthAll c w pack bw births]
 have h:Derives Γ H:=Derives.hyp (by simp [Γ])
 have hb:Derives Γ (birthAll c w pack bw births):=Derives.hyp (by simp [Γ])
 let i:=mspT (witScanT old old (stateAt w pack C0)) C1
 have hz:=Derives.impE (weak0 (birth_preserves_after c w pack bw births C0 i))
   (Derives.andI hb (Derives.andR (Derives.andR h)))
 exact Derives.andI (Derives.andL h) (Derives.andI (Derives.andL (Derives.andR h)) hz)

def birthCases {n:Nat} (c w pack bw births s mask old x y z:Term n) : List (Form n) :=
 rawBirthPrem w pack bw births mask old :: constBirthPrem false c w pack bw births s z mask ::
 constBirthPrem true c w pack bw births s z mask ::
 allGateKinds.map (fun g=>gateBirthPrem g c w pack bw births s x y z mask)

theorem anyForm_ctx {n:Nat} {Γ:List (Form n)} (ls:List (Form n)) (F:Form n)
 (h:Derives Γ (anyForm ls)) (hs:∀ f∈ls,Derives Γ (.imp f F)) : Derives Γ F := by
 induction ls generalizing Γ with
 | nil=>exact Derives.falseE h
 | cons f fs ih=>
   apply Derives.orE h
   · exact Derives.impE (wcons _ (hs f (by simp))) (Derives.hyp (by simp))
   · exact ih (Derives.hyp (by simp)) (fun g hg=>wcons _ (hs g (by simp[hg])))

theorem birthCases_source {n:Nat} (c w pack bw births s mask old x y z:Term n) :
 Derives [birthAll c w pack bw births] (.imp (anyForm (birthCases c w pack bw births s mask old x y z))
   (sat1F mask (stateAt w pack (lenT c)))) := by
 apply Derives.impI
 apply anyForm_ctx (birthCases c w pack bw births s mask old x y z) _ (Derives.hyp (by simp))
 intro f hf
 simp only [birthCases,List.mem_cons] at hf
 rcases hf with h|h|h|h
 · subst f;apply Derives.impI
   have hh:=wcons (rawBirthPrem w pack bw births mask old) (wcons (anyForm (birthCases c w pack bw births s mask old x y z)) (rawBirth_source c w pack bw births mask old))
   have hr:=Derives.impE hh (Derives.hyp (by simp))
   have hp:=Derives.impE (weak0 (rawHistory_source c w pack mask old)) hr
   exact Derives.impE (weak0 (rawPrem_source mask old (stateAt w pack C0) (stateAt w pack (lenT c)))) hp
 · subst f;apply Derives.impI
   have hh:=wcons (constBirthPrem false c w pack bw births s z mask) (wcons (anyForm (birthCases c w pack bw births s mask old x y z)) (constBirth_source false c w pack bw births s z mask))
   have hr:=Derives.impE hh (Derives.hyp (by simp))
   have hp:=Derives.impE (weak0 (constHistory_source false c w pack s z mask)) hr
   exact Derives.impE (weak0 (constant_clause_source false z (stateAt w pack (lenT c)) mask)) hp
 · subst f;apply Derives.impI
   have hh:=wcons (constBirthPrem true c w pack bw births s z mask) (wcons (anyForm (birthCases c w pack bw births s mask old x y z)) (constBirth_source true c w pack bw births s z mask))
   have hr:=Derives.impE hh (Derives.hyp (by simp))
   have hp:=Derives.impE (weak0 (constHistory_source true c w pack s z mask)) hr
   exact Derives.impE (weak0 (constant_clause_source true z (stateAt w pack (lenT c)) mask)) hp
 · obtain ⟨g,_,rfl⟩:=List.mem_map.mp h;apply Derives.impI
   have hh:=wcons (gateBirthPrem g c w pack bw births s x y z mask) (wcons (anyForm (birthCases c w pack bw births s mask old x y z)) (gateBirth_source g c w pack bw births s x y z mask))
   have hr:=Derives.impE hh (Derives.hyp (by simp))
   have hp:=Derives.impE (weak0 (gateHistory_source g c w pack s x y z mask)) hr
   exact Derives.impE (weak0 (gate_clause_source g x y z (stateAt w pack (lenT c)) mask)) hp

theorem birthAll_up {n:Nat} (c w pack bw births:Term n) :
 up (birthAll c w pack bw births)=birthAll (weaken c) (weaken w) (weaken pack) (weaken bw) (weaken births) := by
 unfold up birthAll
 simp only [subst,persistAll_sub,subst_slice_at,lift_subst_weaken,substTerm,liftSub,subst_shift_weaken]
 rfl

def birthCoverageBody {n:Nat} (bc w base oldW oldPack iw info c hw hist bw births:Term n) : Form (n+1) :=
 let j:Term (n+1):=.var 0
 let m:=sliceT (weaken w) (weaken base) j
 let old:=sliceT (weaken oldW) (weaken oldPack) j
 let s:=info4 (weaken iw) (weaken info) j C0
 let x:=info4 (weaken iw) (weaken info) j C1
 let y:=info4 (weaken iw) (weaken info) j C2
 let z:=info4 (weaken iw) (weaken info) j (succT C2)
 .imp (strictF j (lenT (weaken bc))) (anyForm (birthCases
   (weaken c) (weaken hw) (weaken hist) (weaken bw) (weaken births) s m old x y z))

theorem birth_base_all {n:Nat} (bc w base oldW oldPack iw info c hw hist bw births:Term n) :
 Derives [] (.imp (.and (birthAll c hw hist bw births)
   (.all (birthCoverageBody bc w base oldW oldPack iw info c hw hist bw births)))
   (D2146.numericBaseAll bc w base (stateAt hw hist (lenT c)))) := by
 apply Derives.impI;apply Derives.allI;apply Derives.impI
 let j:Term (n+1):=.var 0
 let L:=strictF j (lenT (weaken bc))
 let H:Form n:=.and (birthAll c hw hist bw births)
   (.all (birthCoverageBody bc w base oldW oldPack iw info c hw hist bw births))
 let Γ:List (Form (n+1)):=[L,up H]
 have hh:Derives Γ (up H):=Derives.hyp (by simp [Γ])
 have h':Derives Γ (.and (up (birthAll c hw hist bw births))
   (up (.all (birthCoverageBody bc w base oldW oldPack iw info c hw hist bw births)))) := hh
 have hb:=Derives.andL h'
 rw [birthAll_up] at hb
 have hc:=universal_up_at_var (birthCoverageBody bc w base oldW oldPack iw info c hw hist bw births) (Derives.andR h')
 have hl:Derives Γ L:=Derives.hyp (by simp [Γ])
 have h:=Derives.impE hc hl
 have hlocal:=Derives.impI (birthCases_source (weaken c) (weaken hw) (weaken hist) (weaken bw) (weaken births)
   (info4 (weaken iw) (weaken info) j C0) (sliceT (weaken w) (weaken base) j)
   (sliceT (weaken oldW) (weaken oldPack) j)
   (info4 (weaken iw) (weaken info) j C1) (info4 (weaken iw) (weaken info) j C2)
   (info4 (weaken iw) (weaken info) j (succT C2)))
 have hs:=Derives.impE (Derives.impE (weak0 hlocal) hb) h
 have he : weaken (stateAt hw hist (lenT c)) = stateAt (weaken hw) (weaken hist) (lenT (weaken c)) := by
   rw [←subst_shift_weaken]; unfold stateAt
   simp only [subst_slice_at,subst_lenT,subst_shift_weaken]
 rw [he]; exact hs

theorem archived_birth_base_all (bc w base oldW oldPack iw info c hw hist bw births:Term 12) :
 Archived.PrintedProvable (Archived.closeAll (.imp (.and (birthAll c hw hist bw births)
   (.all (birthCoverageBody bc w base oldW oldPack iw info c hw hist bw births)))
   (D2146.numericBaseAll bc w base (stateAt hw hist (lenT c))))) :=
 exact_archived_transfer _ (birth_base_all bc w base oldW oldPack iw info c hw hist bw births)

#print axioms birthAll_up
#print axioms birth_base_all
#print axioms archived_birth_base_all
#print axioms anyForm_ctx
#print axioms birthCases_source
#print axioms gateBirth_source
#print axioms constBirth_source
#print axioms rawBirth_source
#print axioms gateTerm_congr
#print axioms gate_transition_source
#print axioms gateHistory_source
#print axioms constHistory_source
#print axioms rawHistory_source
#print axioms chronoCases_source
#print axioms chrono_base_all
#print axioms archived_chrono_base_all
end
end Z2155
