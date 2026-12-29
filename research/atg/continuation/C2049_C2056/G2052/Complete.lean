import Uniform
namespace ATG.G2052
open ATG.BinaryPVFormation ATG.G2036 ATG.G2044
noncomputable section
set_option maxHeartbeats 3000000

theorem sat_step_exact (L : NumLaws) (z u c a : Nat) (hz:z≤1) :
 evalCode satStep (a4 z u c a) =
 max z (if B c u.size=1 ∧ B a (u.size/2)=u.size%2 then 1 else 0) := by
 let x:=a4 z u c a
 let j : Term 4:=lenT (.var 1)
 let t : Term 4:=unary bit0Code j
 let v : Term 4:=bitT (.var 3) (mspT j C1)
 let b : Term 4:=bitT (.var 2) j
 let s : Term 4:=mulT b (eqBitT t v)
 change evalTerm (orT (.var 0) s) x=_
 have ht : evalTerm t x=u.size%2 := bit0_exact _
 have hv : evalTerm v x=B a (u.size/2) := by rw [bit_B L]; change B a (ATG.BinaryPVCut.msp u.size 1)=_;rw [L.msp]
 have hb : evalTerm b x=B c u.size := bit_B L _ _ _
 have hs : evalTerm s x=(if B c u.size=1 ∧ B a (u.size/2)=u.size%2 then 1 else 0) := by
   change evalTerm b x * evalTerm (eqBitT t v) x=_
   rw [eqbit_exact _ _ _ (ht ▸ Nat.le_of_lt_succ (Nat.mod_lt _ (by decide))) (hv ▸ B_bit _ _), ht,hv,hb]
   have hcb:=B_bit c u.size
   by_cases he:u.size%2=B a (u.size/2)
   · rw [if_pos he]
     by_cases hc:B c u.size=1
     · rw [if_pos ⟨hc,he.symm⟩,hc]
     · rw [if_neg (fun h=>hc h.1)]
       omega
   · rw [if_neg he,if_neg (fun h=>he h.2.symm),Nat.mul_zero]
 have hs1 : evalTerm s x≤1 := by rw [hs];split<;>omega
 rw [or_exact _ _ _ (show evalTerm (.var 0 : Term 4) x≤1 from hz) hs1,hs]
 rfl

theorem flag_bound {n} (g : Args n→Nat) (h0 h1 : Args (n+2)→Nat)
 (bound : Args (n+1)→Nat) (x : Args n)
 (hb:∀ y,bound (push y x)=1) (y:Nat) :
 recValue g h0 h1 bound x y≤1 := by
 have hc : ∀ a, capValue a 1≤1 := by intro a;unfold capValue;split<;>omega
 rw [recValue]
 split
 · rw [hb];exact hc _
 · split <;> dsimp only <;> rw [hb] <;> exact hc _

theorem sat_scan_iff (L : NumLaws) (y c a : Nat) :
 evalCode satScan (a3 y c a)=1 ↔ ∃ i<y.size,B c i=1 ∧ B a (i/2)=i%2 := by
 induction y using Nat.strongRecOn with
 | ind y ih =>
   by_cases hy:y=0
   · subst y
     change recValue _ _ _ _ _ 0=1 ↔ _
     rw [recValue,dif_pos rfl,L.size0]
     simp [evalCode,evalTerm,C0,C1,capValue]
   · have lt:y/2<y:=by omega
     have hr:=ih (y/2) lt
     let f:=fun i=>if B c i=1 ∧ B a (i/2)=i%2 then 1 else 0
     have hbound : evalCode satScan (a3 (y/2) c a)≤1 := by
       apply flag_bound
       intro y; rfl
     have step : evalCode satScan (a3 y c a)=
       capValue (max (evalCode satScan (a3 (y/2) c a)) (f (y/2).size)) 1 := by
       change recValue _ _ _ _ _ y=_
       rw [recValue,dif_neg hy,ite_self]
       dsimp only
       change capValue (evalCode satStep (a4 (evalCode satScan (a3 (y/2) c a)) (y/2) c a)) 1=_
       rw [sat_step_exact L _ _ _ _ hbound]
     rw [step,cap_one_iff,L.half y hy]
     have hf:f (y/2).size≤1:=by dsimp[f];split<;>omega
     constructor
     · intro h
       by_cases ho:evalCode satScan (a3 (y/2) c a)=1
       · obtain ⟨i,hi,hh⟩:=hr.mp ho
         exact ⟨i,by omega,hh⟩
       · have hn:f (y/2).size=1:=by omega
         refine ⟨(y/2).size,by omega,?_⟩
         dsimp[f] at hn;split at hn <;> simp_all
     · rintro ⟨i,hi,h⟩
       by_cases hj:i<(y/2).size
       · have hp:=hr.mpr ⟨i,hj,h⟩
         omega
       · have he:i=(y/2).size:=by omega
         subst i
         have hf1:f (y/2).size=1:=if_pos h
         omega

theorem sat_code_iff (L : NumLaws) (c a : Nat) :
 evalCode satCode (a2 c a)=1 ↔ MaskSat c a := by
 have he : evalCode satCode (a2 c a)=evalCode satScan (a3 c c a) := by
   change evalCode satScan _=evalCode satScan _
   congr 1;funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases <;> rfl
 rw [he,sat_scan_iff L]
 constructor
 · rintro ⟨i,_,h⟩;exact ⟨i,h⟩
 · rintro ⟨i,h⟩;exact ⟨i,bit_within L (Nat.le_refl c) h.1,h⟩


-- Compositional evaluator lemmas avoid expanding the intrinsic Code trees.
theorem mul_value {n} (a b : Term n) (x : Args n) :
 evalTerm (mulT a b) x=evalTerm a x*evalTerm b x := rfl
theorem add_value {n} (a b : Term n) (x : Args n) :
 evalTerm (addT a b) x=evalTerm a x+evalTerm b x := rfl
theorem len_value {n} (a : Term n) (x : Args n) :
 evalTerm (lenT a) x=(evalTerm a x).size := rfl
theorem succ_value {n} (a : Term n) (x : Args n) :
 evalTerm (succT a) x=evalTerm a x+1 := rfl
theorem msp_value (L : NumLaws) {n} (a b : Term n) (x : Args n) :
 evalTerm (mspT a b) x=evalTerm a x/2^evalTerm b x := by
 change ATG.BinaryPVCut.msp (evalTerm a x) (evalTerm b x)=_
 rw [L.msp]
theorem zero_value {n} (a : Term n) (x : Args n) :
 evalTerm (zeroT a) x=(if evalTerm a x=0 then 1 else 0) := zcheck_exact _
theorem less_value (L : NumLaws) {n} (a b : Term n) (x : Args n) :
 evalTerm (lessT a b) x=(if evalTerm a x<evalTerm b x then 1 else 0) := by
 have he : evalTerm (lessT a b) x=evalCode lessCode (a2 (evalTerm a x) (evalTerm b x)) := by
   change evalCode lessCode _=evalCode lessCode _
   congr 1;funext j;cases j using Fin.cases <;> rfl
 rw [he,less_code_exact L]
theorem weak_value {n} (a b : Term n) (x : Args n) :
 evalTerm (binary weakCode a b) x=evalCode weakCode (a2 (evalTerm a x) (evalTerm b x)) := by
 change evalCode weakCode _=evalCode weakCode _
 congr 1;funext j;cases j using Fin.cases <;> rfl
theorem res_value {n} (a b c d : Term n) (x : Args n) :
 evalTerm (quaternary resCode a b c d) x=evalCode resCode (a4 (evalTerm a x) (evalTerm b x) (evalTerm c x) (evalTerm d x)) := by
 change evalCode resCode _=evalCode resCode _
 congr 1
 funext j
 cases j using Fin.cases with
 | zero=>rfl
 | succ j=>cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases <;> rfl

def bor (a b : Nat) : Nat := ((a+b)%2+a*b)%2
theorem bor_value {n} (a b : Term n) (x : Args n) :
 evalTerm (orT a b) x=bor (evalTerm a x) (evalTerm b x) := by
 unfold orT bor
 rw [xor_exact,xor_exact,mul_value]
theorem bor_bound (a b : Nat) : bor a b≤1 := by unfold bor;omega
theorem bor_one (a b : Nat) (ha:a≤1) (hb:b≤1) :
 bor a b=1 ↔ a=1∨b=1 := by
 have hA:a=0∨a=1:=by omega
 have hB:b=0∨b=1:=by omega
 rcases hA with h|h <;> rcases hB with k|k <;> simp [bor,h,k]

def slot (w pack i : Nat) := (pack/2^(w.size*i))%2^w.size
def row (w pack i k : Nat) := slot w pack (5*i+k)
theorem row_value (L : NumLaws) {n} (w p i k : Term n) (x : Args n) :
 evalTerm (rowField w p i k) x=row (evalTerm w x) (evalTerm p x) (evalTerm i x) (evalTerm k x) := by
 unfold rowField row slot
 rw [slice_exact L,add_value,mul_value]
 rfl

def a7 (z u w b bc r cap : Nat) : Args 7 := Fin.cases z (Fin.cases u (a5 w b bc r cap))
def bInp (i w base bc rows:Nat) :=
 (if row w rows i 1=0 then 1 else 0)*
 ((if row w rows i 2<bc.size then 1 else 0)*
  (if row w rows i 0=slot w base (row w rows i 2) then 1 else 0))
def bRes (i w rows:Nat) :=
 (if row w rows i 1=1 then 1 else 0)*
 (((if row w rows i 2<i then 1 else 0)*(if row w rows i 3<i then 1 else 0))*
  evalCode resCode (a4 (row w rows (row w rows i 2) 0) (row w rows (row w rows i 3) 0)
  (row w rows i 0) (row w rows i 4)))
def bWeak (i w rows:Nat) :=
 (if row w rows i 1=2 then 1 else 0)*
 ((if row w rows i 2<i then 1 else 0)*
 evalCode weakCode (a2 (row w rows (row w rows i 2) 0) (row w rows i 0)))
def localFlag (i w base bc rows cap:Nat) :=
 (if row w rows i 0/2^cap=0 then 1 else 0)*
 bor (bInp i w base bc rows) (bor (bRes i w rows) (bWeak i w rows))

theorem proof_step_exact (L:NumLaws) (z u w b bc r cap:Nat) :
 evalCode proofStep (a7 z u w b bc r cap)=z*localFlag u.size w b bc r cap := by
 unfold proofStep
 rw [evalCode]
 simp only [mul_value,zero_value,msp_value L,bor_value,eq_term_value L,less_value L,row_value L,
  res_value,weak_value,slice_exact L,len_value]
 rfl

def goalFlag (i w rows lc gs:Nat) :=
 (if slot w gs (2*i)<lc.size then 1 else 0)*
 (if slot w gs (2*i+1)=row w rows (slot w gs (2*i)) 0 then 1 else 0)

theorem goal_step_exact (L:NumLaws) (z u w rows lc gs:Nat) :
 evalCode goalStep (a6 z u w rows lc gs)=z*goalFlag u.size w rows lc gs := by
 unfold goalStep
 rw [evalCode]
 simp only [mul_value,eq_term_value L,less_value L,row_value L,slice_exact L,len_value,succ_value]
 rfl


theorem weak_bound (a b : Nat) : evalCode weakCode (a2 a b)≤1 := by
 have he : evalCode weakCode (a2 a b)=evalCode weakScan (a3 a a b) := by
   change evalCode weakScan _=evalCode weakScan _
   congr 1;funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases <;> rfl
 rw [he]
 apply flag_bound
 intro y;rfl

theorem res_bound (L:NumLaws) (a b r p : Nat) : evalCode resCode (a4 a b r p)≤1 := by
 change (evalTerm (bitT (.var 0) (.var 3)) (a4 a b r p) *
   evalTerm (bitT (.var 1) (flipT (.var 3))) (a4 a b r p)) *
   evalTerm (resScanT (succT (addT (addT (.var 0) (.var 1)) (.var 2)))
                       (.var 0) (.var 1) (.var 2) (.var 3)) (a4 a b r p)≤1
 rw [bit_B L,bit_B L,flip_term L]
 have he : evalTerm (resScanT (succT (addT (addT (.var 0) (.var 1)) (.var 2)))
                       (.var 0) (.var 1) (.var 2) (.var 3)) (a4 a b r p)
     = evalCode resScan (a5 (a+b+r+1) a b r p) := by
   change evalCode resScan _=evalCode resScan _
   congr 1;funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases with
     | zero=>rfl
     | succ j=>cases j using Fin.cases with
       | zero=>rfl
       | succ j=>cases j using Fin.cases <;> rfl
 rw [he]
 have hf : evalCode resScan (a5 (a+b+r+1) a b r p)≤1 := by
   apply flag_bound
   intro y;rfl
 have h1:=B_bit a p
 have h2:=B_bit b (flipNum p)
 exact Nat.le_trans (Nat.mul_le_mul (Nat.mul_le_mul h1 h2) hf) (by decide)

theorem bInp_bound (i w b bc r:Nat) : bInp i w b bc r≤1 := by
 unfold bInp
 split <;> split <;> split <;> simp
theorem bRes_bound (L:NumLaws) (i w r:Nat) : bRes i w r≤1 := by
 unfold bRes
 split <;> split <;> split <;> simp [res_bound L]
theorem bWeak_bound (i w r:Nat) : bWeak i w r≤1 := by
 unfold bWeak
 split <;> split <;> simp [weak_bound]
theorem local_flag_iff (L:NumLaws) (i w b bc r cap:Nat) :
 localFlag i w b bc r cap=1 ↔ row w r i 0/2^cap=0 ∧
 ((row w r i 1=0 ∧ row w r i 2<bc.size ∧ row w r i 0=slot w b (row w r i 2))
 ∨ (row w r i 1=1 ∧ row w r i 2<i ∧ row w r i 3<i ∧
    evalCode resCode (a4 (row w r (row w r i 2) 0) (row w r (row w r i 3) 0)
    (row w r i 0) (row w r i 4))=1)
 ∨ (row w r i 1=2 ∧ row w r i 2<i ∧
    evalCode weakCode (a2 (row w r (row w r i 2) 0) (row w r i 0))=1)) := by
 unfold localFlag
 rw [mul_one_iff,bor_one _ _ (bInp_bound ..) (bor_bound ..),
     bor_one _ _ (bRes_bound L ..) (bWeak_bound ..)]
 unfold bInp bRes bWeak
 simp only [mul_one_iff]
 simp [and_assoc]

theorem goal_flag_iff (i w r lc gs:Nat) :
 goalFlag i w r lc gs=1 ↔ slot w gs (2*i)<lc.size ∧
 slot w gs (2*i+1)=row w r (slot w gs (2*i)) 0 := by
 unfold goalFlag
 rw [mul_one_iff]
 simp

theorem proof_scan_iff (L:NumLaws) (c w b bc r cap:Nat) :
 evalCode proofScan (a6 c w b bc r cap)=1 ↔ ∀ i<c.size,localFlag i w b bc r cap=1 := by
 change recValue (evalCode (.compose C1)) (evalCode proofStep) (evalCode proofStep)
     (evalCode (.compose C1)) (a5 w b bc r cap) c=1 ↔ _
 exact flag_scan L _ _ _ _ _ _ (by rfl) (by intro y;rfl)
   (fun z u=>proof_step_exact L z u w b bc r cap)
   (fun z u=>proof_step_exact L z u w b bc r cap) c

theorem goal_scan_iff (L:NumLaws) (c w r lc gs:Nat) :
 evalCode goalScan (a5 c w r lc gs)=1 ↔ ∀ i<c.size,goalFlag i w r lc gs=1 := by
 change recValue (evalCode (.compose C1)) (evalCode goalStep) (evalCode goalStep)
     (evalCode (.compose C1)) (a4 w r lc gs) c=1 ↔ _
 exact flag_scan L _ _ _ _ _ _ (by rfl) (by intro y;rfl)
   (fun z u=>goal_step_exact L z u w r lc gs)
   (fun z u=>goal_step_exact L z u w r lc gs) c

theorem base_step_exact (L:NumLaws) (z u w b cap:Nat) :
 evalCode baseStep (a5 z u w b cap)=z*(if slot w b u.size/2^cap=0 then 1 else 0) := by
 unfold baseStep
 rw [evalCode]
 simp only [mul_value,zero_value,msp_value L,slice_exact L,len_value]
 rfl
theorem base_scan_iff (L:NumLaws) (bc w b cap:Nat) :
 evalCode baseScan (a4 bc w b cap)=1 ↔ ∀ i<bc.size,slot w b i/2^cap=0 := by
 change recValue (evalCode (.compose C1)) (evalCode baseStep) (evalCode baseStep)
     (evalCode (.compose C1)) (a3 w b cap) bc=1 ↔ _
 have h := flag_scan L (evalCode (.compose C1 : Code 3)) (evalCode baseStep) (evalCode baseStep)
      (evalCode (.compose C1 : Code 4)) (a3 w b cap)
      (fun i=>if slot w b i/2^cap=0 then 1 else 0) (by rfl) (by intro y;rfl)
      (fun z u=>base_step_exact L z u w b cap) (fun z u=>base_step_exact L z u w b cap) bc
 rw [h]
 simp

theorem proof_code_iff (L:NumLaws) (c w b bc r cap:Nat) :
 evalCode proofCode (a6 c w b bc r cap)=1 ↔
 b/2^(w.size*bc.size)=0 ∧ r/2^(5*(w.size*c.size))=0 ∧ w≠0 ∧
 (∀ i<bc.size,slot w b i/2^cap=0) ∧
 (∀ i<c.size,localFlag i w b bc r cap=1) := by
 unfold proofCode
 rw [evalCode]
 simp only [mul_value,zero_value,msp_value L,len_value,neg_exact]
 have he : evalTerm (quaternary baseScan (.var 3) (.var 1) (.var 2) (.var 5))
       (a6 c w b bc r cap)=evalCode baseScan (a4 bc w b cap) := by
   change evalCode baseScan _=evalCode baseScan _
   congr 1;funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases with
     | zero=>rfl
     | succ j=>cases j using Fin.cases <;> rfl
 have hf : evalTerm (.app proofScan Term.var) (a6 c w b bc r cap)=evalCode proofScan (a6 c w b bc r cap) := by
   change evalCode proofScan _=evalCode proofScan _
   congr 1
 rw [he,hf]
 change (if b/2^(w.size*bc.size)=0 then 1 else 0)*
  ((if r/2^(5*(w.size*c.size))=0 then 1 else 0)*
  ((((if w=0 then 1 else 0)+1)%2)*
   (evalCode baseScan (a4 bc w b cap)*evalCode proofScan (a6 c w b bc r cap))))=1 ↔ _
 simp only [mul_one_iff,base_scan_iff L,proof_scan_iff L]
 by_cases hw:w=0 <;> simp [hw]

theorem goal_code_iff (L:NumLaws) (c w r lc gs:Nat) :
 evalCode goalCode (a5 c w r lc gs)=1 ↔ gs/2^(2*(w.size*c.size))=0 ∧ w≠0 ∧
 ∀ i<c.size,goalFlag i w r lc gs=1 := by
 unfold goalCode
 rw [evalCode]
 simp only [mul_value,zero_value,msp_value L,len_value,neg_exact]
 have he : evalTerm (.app goalScan Term.var) (a5 c w r lc gs)=evalCode goalScan (a5 c w r lc gs) := by
   change evalCode goalScan _=evalCode goalScan _
   congr 1
 rw [he]
 change (if gs/2^(2*(w.size*c.size))=0 then 1 else 0)*
  ((((if w=0 then 1 else 0)+1)%2)*evalCode goalScan (a5 c w r lc gs))=1 ↔ _
 simp only [mul_one_iff,goal_scan_iff L]
 by_cases hw:w=0 <;> simp [hw]

-- Every accepted row follows from the *explicit* packed base premise.
theorem proof_scan_sound (L:NumLaws) (c w b bc r cap a:Nat)
 (hp:evalCode proofScan (a6 c w b bc r cap)=1)
 (hb:∀ j<bc.size,MaskSat (slot w b j) a) :
 ∀ i<c.size,MaskSat (row w r i 0) a := by
 have hrows:∀ i<c.size,localFlag i w b bc r cap=1 := (proof_scan_iff L ..).mp hp
 intro i
 induction i using Nat.strongRecOn with
 | ind i ih=>
   intro hi
   have hlocal := ((local_flag_iff L ..).mp (hrows i hi)).2
   rcases hlocal with hinput|hres|hweak
   · rw [hinput.2.2];exact hb _ hinput.2.1
   · exact res_preserves_sat L _ _ _ _ _ hres.2.2.2
        (ih _ hres.2.1 (by omega)) (ih _ hres.2.2.1 (by omega))
   · exact weak_preserves_sat L _ _ _ hweak.2.2 (ih _ hweak.2.1 (by omega))

theorem accepted_goals_sound (L:NumLaws) (c w b bc r cap gc gs a:Nat)
 (hp:evalCode proofCode (a6 c w b bc r cap)=1)
 (hg:evalCode goalCode (a5 gc w r c gs)=1)
 (hb:∀ j<bc.size,evalCode satCode (a2 (slot w b j) a)=1) :
 ∀ i<gc.size,evalCode satCode (a2 (slot w gs (2*i+1)) a)=1 := by
 have hproof := proof_scan_sound L c w b bc r cap a
   ((proof_scan_iff L ..).mpr (((proof_code_iff L ..).mp hp).2.2.2.2))
   (fun j hj=>(sat_code_iff L ..).mp (hb j hj))
 have hgoals := ((goal_code_iff L ..).mp hg).2.2
 intro i hi
 have h := (goal_flag_iff i w r c gs).mp (hgoals i hi)
 rw [h.2]
 exact (sat_code_iff L ..).mpr (hproof _ h.1)

#print axioms sat_step_exact
#print axioms flag_bound
#print axioms sat_scan_iff
#print axioms sat_code_iff
#print axioms mul_value
#print axioms add_value
#print axioms len_value
#print axioms succ_value
#print axioms msp_value
#print axioms zero_value
#print axioms less_value
#print axioms weak_value
#print axioms res_value
#print axioms bor_value
#print axioms bor_bound
#print axioms bor_one
#print axioms row_value
#print axioms proof_step_exact
#print axioms goal_step_exact
#print axioms weak_bound
#print axioms res_bound
#print axioms bInp_bound
#print axioms bRes_bound
#print axioms bWeak_bound
#print axioms local_flag_iff
#print axioms goal_flag_iff
#print axioms proof_scan_iff
#print axioms goal_scan_iff
#print axioms base_step_exact
#print axioms base_scan_iff
#print axioms proof_code_iff
#print axioms goal_code_iff
#print axioms proof_scan_sound
#print axioms accepted_goals_sound
end
end ATG.G2052
