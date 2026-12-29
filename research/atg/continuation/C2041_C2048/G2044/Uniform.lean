import Correctness
namespace ATG.G2044
open ATG.BinaryPVFormation ATG.G2036
noncomputable section

-- Explicit numerical identities, known for historical Nat.size/msp/smash.
-- A stand-alone Std replay gives a separate proved adapter instance.
structure NumLaws where
 size0 : (0:Nat).size=0
 size1 : (1:Nat).size=1
 half : ∀ x:Nat, x≠0 → x.size=(x/2).size+1
 upper : ∀ x:Nat, x<2^x.size
 msp : ∀ x i:Nat, ATG.BinaryPVCut.msp x i=x/2^i
 smash : ∀ x y:Nat, ATG.BinaryPVCut.smash x y=2^(x.size*y.size)

def a2 (a b : Nat) : Args 2 := Fin.cases a (fun _=>b)
def a3 (a b c : Nat) : Args 3 := Fin.cases a (Fin.cases b (fun _=>c))
def a4 (a b c d : Nat) : Args 4 := Fin.cases a (Fin.cases b (Fin.cases c (fun _=>d)))
def a5 (a b c d e : Nat) : Args 5 := Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (fun _=>e))))
def a6 (a b c d e f : Nat) : Args 6 := Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d (Fin.cases e (fun _=>f)))))
def B (a i : Nat) : Nat := (a/2^i)%2

theorem low_bit_step (a i : Nat) :
 a % 2^(i+1) = a % 2^i + 2^i * B a i := by
 let m := 2^i
 have hm : 0<m := Nat.pow_pos (by decide)
 have hlow : a%m<m := Nat.mod_lt _ hm
 have hq := Nat.mod_add_div (a/m) 2
 have ha := Nat.mod_add_div a m
 have he : a = (a%m + m*((a/m)%2))+(m*2)*(a/m/2) := by
    calc
      a = a%m+m*(a/m) := ha.symm
      _ = a%m+m*((a/m)%2+2*(a/m/2)) := by rw [hq]
      _ = _ := by rw [Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]
 have hb : (a/m)%2=0 ∨ (a/m)%2=1 := Nat.mod_two_eq_zero_or_one _
 have hsmall : a%m + m*((a/m)%2) < m*2 := by
    rcases hb with h|h <;> rw [h] <;> simp <;> omega
 change a%(2^i*2)=a%m + m*((a/m)%2)
 change a%(m*2)=_
 calc
   a%(m*2) = ((a%m + m*((a/m)%2))+(m*2)*(a/m/2))%(m*2) := congrArg (fun z=>z%(m*2)) he
   _ = _ := by rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hsmall]

theorem low_step_exact (L : NumLaws) (z u a : Nat) :
 evalCode lowStep (a3 z u a) = z + B a u.size * 2^u.size := by
 change z + evalTerm (bitT (.var 2) (lenT (.var 1))) (a3 z u a) *
   ATG.BinaryPVCut.smash u 1 = _
 rw [bit_exact,L.msp,L.smash,L.size1,Nat.mul_one]
 rfl

theorem low_exact (L : NumLaws) (a y : Nat) :
 evalCode lowCode (a2 y a) = a % 2^y.size := by
 induction y using Nat.strongRecOn with
 | ind y ih =>
   by_cases hy : y=0
   · subst y
     change recValue _ _ _ _ _ 0=_
     rw [recValue,dif_pos rfl,L.size0]
     simp [evalCode,evalTerm,C0,C1,capValue,Nat.mod_one]
   · have hlt : y/2<y := by omega
     have hrec := ih (y/2) hlt
     have hsize := L.half y hy
     change recValue (evalCode (.compose C0)) (evalCode lowStep) (evalCode lowStep)
        (evalCode (.compose (smashT (.var 0) C1))) (fun _=>a) y = _
     rw [recValue,dif_neg hy,ite_self]
     change capValue (evalCode lowStep (a3 (evalCode lowCode (a2 (y/2) a)) (y/2) a))
         (ATG.BinaryPVCut.smash y 1) = _
     rw [low_step_exact L,hrec,L.smash,L.size1,Nat.mul_one,hsize]
     rw [show a % 2^(y/2).size + B a (y/2).size * 2^(y/2).size
          = a % 2^((y/2).size+1) from by rw [low_bit_step,Nat.mul_comm]]
     exact capValue_eq (Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide))))

theorem slice_exact (L : NumLaws) {n : Nat} (w a i : Term n) (x : Args n) :
 evalTerm (sliceT w a i) x =
 (evalTerm a x / 2^((evalTerm w x).size * evalTerm i x)) % 2^(evalTerm w x).size := by
 change evalCode lowCode (a2 (evalTerm w x)
   (ATG.BinaryPVCut.msp (evalTerm a x) ((evalTerm w x).size * evalTerm i x))) = _
 rw [low_exact L,L.msp]

theorem B_bit (a i : Nat) : B a i≤1 := by unfold B; omega
theorem bit_B (L : NumLaws) {n} (a i : Term n) (x : Args n) :
 evalTerm (bitT a i) x=B (evalTerm a x) (evalTerm i x) := by rw [bit_exact,L.msp];rfl
theorem mul_one_iff (a b : Nat) : a*b=1 ↔ a=1 ∧ b=1 := by
 constructor
 · intro h
   have ha : 0<a := by cases a <;> simp_all
   have hb : 0<b := by cases b <;> simp_all
   have h1 := Nat.le_mul_of_pos_right a hb
   have h2 := Nat.le_mul_of_pos_left b ha
   omega
 · rintro ⟨rfl,rfl⟩;rfl
theorem cap_one_iff (a : Nat) : capValue a 1=1 ↔ a=1 := by unfold capValue;split <;> omega

-- Uniform standard theorem for actual paid AND-flag scans; fixed
-- parameters in the historical notation recursion remain explicit.
theorem flag_scan (L : NumLaws) {n : Nat}
 (g : Args n→Nat) (h0 h1 : Args (n+2)→Nat) (bound : Args (n+1)→Nat)
 (x : Args n) (f : Nat→Nat)
 (hg : g x=1) (hb : ∀ y,bound (push y x)=1)
 (hz : ∀ z u,h0 (push z (push u x))=z*f u.size)
 (ho : ∀ z u,h1 (push z (push u x))=z*f u.size)
 (y : Nat) :
 recValue g h0 h1 bound x y=1 ↔ ∀ i<y.size,f i=1 := by
 induction y using Nat.strongRecOn with
 | ind y ih =>
   by_cases hy:y=0
   · subst y
     rw [recValue,dif_pos rfl,hg,hb,L.size0,cap_one_iff]
     simp
   · have lt:y/2<y:=by omega
     have hr:=ih (y/2) lt
     have step : recValue g h0 h1 bound x y =
       capValue (recValue g h0 h1 bound x (y/2)*f (y/2).size) 1 := by
       rw [recValue,dif_neg hy,hb]
       split
       · simp only [hz]
       · simp only [ho]
     rw [step,cap_one_iff,mul_one_iff,hr,L.half y hy]
     constructor
     · rintro ⟨hp,hn⟩ i hi
       by_cases ht:i<(y/2).size
       · exact hp i ht
       · have he:i=(y/2).size:=by omega
         simpa [he] using hn
     · intro h
       exact ⟨fun i hi=>h i (by omega),h _ (by omega)⟩

theorem eq_step_exact (L : NumLaws) (z u a b : Nat) :
 evalCode eqStep (a4 z u a b)=z*(if B a u.size=B b u.size then 1 else 0) := by
 let t : Term 4 := bitT (.var 2) (lenT (.var 1))
 let w : Term 4 := bitT (.var 3) (lenT (.var 1))
 change z*evalTerm (eqBitT t w) (a4 z u a b)=_
 have ht : evalTerm t (a4 z u a b)=B a u.size := bit_B L _ _ _
 have hw : evalTerm w (a4 z u a b)=B b u.size := bit_B L _ _ _
 rw [eqbit_exact _ _ _ (ht ▸ B_bit _ _) (hw ▸ B_bit _ _),ht,hw]

theorem eq_scan_iff (L : NumLaws) (y a b : Nat) :
 evalCode eqScan (a3 y a b)=1 ↔ ∀ i<y.size,B a i=B b i := by
 change recValue (evalCode (.compose C1)) (evalCode eqStep) (evalCode eqStep)
   (evalCode (.compose C1)) (a2 a b) y=1 ↔ _
 have hscan := flag_scan L (evalCode (.compose C1 : Code 2)) (evalCode eqStep) (evalCode eqStep)
   (evalCode (.compose C1 : Code 3)) (a2 a b) (fun i=>if B a i=B b i then 1 else 0)
   (by rfl) (by intro y;rfl)
   (fun z u=>eq_step_exact L z u a b) (fun z u=>eq_step_exact L z u a b) y
 rw [hscan]
 constructor
 · intro h i hi
   have hh:=h i hi
   split at hh <;> simp_all
 · intro h i hi
   rw [if_pos (h i hi)]

theorem low_eq_of_bits (a b j : Nat) (h : ∀ i<j,B a i=B b i) :
 a % 2^j=b % 2^j := by
 induction j with
 | zero => simp [Nat.mod_one]
 | succ j ih =>
   rw [low_bit_step,low_bit_step,ih (fun i hi=>h i (by omega)),h j (by omega)]

theorem eq_code_iff (L : NumLaws) (a b : Nat) :
 evalCode eqCode (a2 a b)=1 ↔ a=b := by
 let y:=a+b+1
 have he : evalCode eqCode (a2 a b) = evalCode eqScan (a3 y a b) := by
   change evalCode eqScan _ = evalCode eqScan _
   congr 1
   funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases with
     | zero=>rfl
     | succ j=>rfl
 rw [he,eq_scan_iff L y a b]
 constructor
 · intro h
   have ha:a<2^y.size := Nat.lt_of_le_of_lt (by dsimp [y];omega) (L.upper y)
   have hb:b<2^y.size := Nat.lt_of_le_of_lt (by dsimp [y];omega) (L.upper y)
   have he:=low_eq_of_bits a b y.size h
   rwa [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb] at he
 · rintro rfl i hi;rfl

theorem weak_step_exact (L : NumLaws) (z u a b : Nat) :
 evalCode weakStep (a4 z u a b) =
 z*(if B a u.size=1 → B b u.size=1 then 1 else 0) := by
 let t : Term 4 := bitT (.var 2) (lenT (.var 1))
 let w : Term 4 := bitT (.var 3) (lenT (.var 1))
 change z*evalTerm (orT (negT t) w) (a4 z u a b)=_
 have ht : evalTerm t (a4 z u a b)=B a u.size := bit_B L _ _ _
 have hw : evalTerm w (a4 z u a b)=B b u.size := bit_B L _ _ _
 have hneg : evalTerm (negT t) (a4 z u a b)=(B a u.size+1)%2 := by rw [neg_exact,ht]
 rw [or_exact _ _ _ (by rw [hneg];omega) (hw ▸ B_bit _ _),hneg,hw]
 have ha : B a u.size=0 ∨ B a u.size=1 := by unfold B;omega
 have hb : B b u.size=0 ∨ B b u.size=1 := by unfold B;omega
 rcases ha with ha|ha <;> rcases hb with hb|hb <;> simp [ha,hb]
theorem weak_code_iff (L : NumLaws) (a b : Nat) :
 evalCode weakCode (a2 a b)=1 ↔ ∀ i<a.size,B a i=1→B b i=1 := by
 have he : evalCode weakCode (a2 a b)=evalCode weakScan (a3 a a b) := by
   change evalCode weakScan _ = evalCode weakScan _
   congr 1
   funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases with
     | zero=>rfl
     | succ j=>rfl
 rw [he]
 change recValue (evalCode (.compose C1)) (evalCode weakStep) (evalCode weakStep)
    (evalCode (.compose C1)) (a2 a b) a=1 ↔ _
 have hs := flag_scan L (evalCode (.compose C1 : Code 2)) (evalCode weakStep) (evalCode weakStep)
    (evalCode (.compose C1 : Code 3)) (a2 a b)
    (fun i=>if B a i=1→B b i=1 then 1 else 0)
    (by rfl) (by intro y;rfl)
    (fun z u=>weak_step_exact L z u a b) (fun z u=>weak_step_exact L z u a b) a
 rw [hs]
 constructor
 · intro h i hi
   have hh:=h i hi
   split at hh <;> simp_all
 · intro h i hi
   rw [if_pos (h i hi)]

theorem eq_code_bound (a b : Nat) : evalCode eqCode (a2 a b)≤1 := by
 let y := a+b+1
 have he : evalCode eqCode (a2 a b)=evalCode eqScan (a3 y a b) := by
   change evalCode eqScan _ = evalCode eqScan _
   congr 1
   funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases with
     | zero=>rfl
     | succ j=>rfl
 rw [he]
 change recValue _ _ _ (evalCode (.compose C1)) (a2 a b) y≤1
 exact recValue_bound _ _ _ _ _ _
theorem eq_code_value (L : NumLaws) (a b : Nat) :
 evalCode eqCode (a2 a b)=(if a=b then 1 else 0) := by
 have hb:=eq_code_bound a b
 by_cases h:a=b
 · rw [if_pos h];exact (eq_code_iff L a b).mpr h
 · rw [if_neg h]
   have hn : evalCode eqCode (a2 a b)≠1 := fun hh=>h ((eq_code_iff L a b).mp hh)
   omega
theorem eq_term_value (L : NumLaws) {n} (a b : Term n) (x : Args n) :
 evalTerm (eqT a b) x=(if evalTerm a x=evalTerm b x then 1 else 0) := by
 have he : evalTerm (eqT a b) x=evalCode eqCode (a2 (evalTerm a x) (evalTerm b x)) := by
   change evalCode eqCode _=evalCode eqCode _
   congr 1
   funext j
   cases j using Fin.cases <;> rfl
 rw [he,eq_code_value L]

def flipNum (p : Nat) : Nat := 2*(p/2)+(p%2+1)%2
def dropped (a p i : Nat) : Nat := if i=p then 0 else B a i
def resBit (a b p i : Nat) : Nat := max (dropped a p i) (dropped b (flipNum p) i)

theorem flip_term (L : NumLaws) {n} (p : Term n) (x : Args n) :
 evalTerm (flipT p) x=flipNum (evalTerm p x) := by
 change 2*ATG.BinaryPVCut.msp (evalTerm p x) 1 + evalTerm (negT (unary bit0Code p)) x = _
 rw [L.msp,neg_exact]
 change 2*(evalTerm p x/2) + (evalCode bit0Code (fun _=>evalTerm p x)+1)%2=_
 rw [bit0_exact]
 rfl

theorem drop_term (L : NumLaws) {n} (a p i : Term n) (x : Args n) :
 evalTerm (mulT (bitT a i) (negT (eqT i p))) x =
 dropped (evalTerm a x) (evalTerm p x) (evalTerm i x) := by
 change evalTerm (bitT a i) x * evalTerm (negT (eqT i p)) x=_
 rw [bit_B L,neg_exact,eq_term_value L]
 unfold dropped
 split <;> simp_all

theorem res_step_exact (L : NumLaws) (z u a b r p : Nat) :
 evalCode resStep (a6 z u a b r p)=z*(if B r u.size=resBit a b p u.size then 1 else 0) := by
 let i : Term 6 := lenT (.var 1)
 let x := a6 z u a b r p
 let left : Term 6 := mulT (bitT (.var 2) i) (negT (eqT i (.var 5)))
 let right : Term 6 := mulT (bitT (.var 3) i) (negT (eqT i (flipT (.var 5))))
 let out : Term 6 := bitT (.var 4) i
 change z*evalTerm (eqBitT out (orT left right)) x=_
 have hl : evalTerm left x=dropped a p u.size := drop_term L _ _ _ _
 have hr : evalTerm right x=dropped b (flipNum p) u.size := by
   rw [show evalTerm right x=dropped b (evalTerm (flipT (.var 5 : Term 6)) x) u.size from drop_term L _ _ _ _]
   rw [flip_term L];rfl
 have ho : evalTerm out x=B r u.size := bit_B L _ _ _
 have hb1 : evalTerm left x≤1 := by rw [hl];unfold dropped;split;omega;exact B_bit _ _
 have hb2 : evalTerm right x≤1 := by rw [hr];unfold dropped;split;omega;exact B_bit _ _
 have he := or_exact left right x hb1 hb2
 rw [hl,hr] at he
 have hres : evalTerm (orT left right) x=resBit a b p u.size := he
 have hh : evalTerm (orT left right) x≤1 := by rw [he]; rw [←hl,←hr]; omega
 rw [eqbit_exact _ _ _ (ho ▸ B_bit _ _) hh,ho,hres]

theorem res_scan_iff (L : NumLaws) (y a b r p : Nat) :
 evalCode resScan (a5 y a b r p)=1 ↔
 ∀ i<y.size,B r i=resBit a b p i := by
 change recValue (evalCode (.compose C1)) (evalCode resStep) (evalCode resStep)
   (evalCode (.compose C1)) (a4 a b r p) y=1 ↔ _
 have hs := flag_scan L (evalCode (.compose C1 : Code 4)) (evalCode resStep) (evalCode resStep)
   (evalCode (.compose C1 : Code 5)) (a4 a b r p)
   (fun i=>if B r i=resBit a b p i then 1 else 0)
   (by rfl) (by intro y;rfl)
   (fun z u=>res_step_exact L z u a b r p) (fun z u=>res_step_exact L z u a b r p) y
 rw [hs]
 constructor
 · intro h i hi
   have hh:=h i hi
   split at hh <;> simp_all
 · intro h i hi
   rw [if_pos (h i hi)]

theorem res_code_iff (L : NumLaws) (a b r p : Nat) :
 evalCode resCode (a4 a b r p)=1 ↔
 B a p=1 ∧ B b (flipNum p)=1 ∧ ∀ i<(a+b+r+1).size,B r i=resBit a b p i := by
 change (evalTerm (bitT (.var 0) (.var 3)) (a4 a b r p) *
   evalTerm (bitT (.var 1) (flipT (.var 3))) (a4 a b r p)) *
   evalTerm (resScanT (succT (addT (addT (.var 0) (.var 1)) (.var 2)))
                       (.var 0) (.var 1) (.var 2) (.var 3)) (a4 a b r p)=1 ↔ _
 rw [bit_B L,bit_B L,flip_term L]
 have he : evalTerm (resScanT (succT (addT (addT (.var 0) (.var 1)) (.var 2)))
                       (.var 0) (.var 1) (.var 2) (.var 3)) (a4 a b r p)
     = evalCode resScan (a5 (a+b+r+1) a b r p) := by
   change evalCode resScan _=evalCode resScan _
   congr 1
   funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases with
     | zero=>rfl
     | succ j=>cases j using Fin.cases with
       | zero=>rfl
       | succ j=>cases j using Fin.cases <;> rfl
 rw [he,mul_one_iff,mul_one_iff,res_scan_iff L]
 change ((B a p=1 ∧ B b (flipNum p)=1) ∧ _) ↔ _
 exact and_assoc

theorem choose_value {n} (b a c : Term n) (x : Args n) (hb : evalTerm b x≤1) :
 evalTerm (chooseT b a c) x=(if evalTerm b x=1 then evalTerm a x else evalTerm c x) := by
 change evalTerm b x * evalTerm a x + evalTerm (negT b) x * evalTerm c x=_
 rw [neg_exact]
 have h : evalTerm b x=0 ∨ evalTerm b x=1 := by omega
 rcases h with h|h <;> simp [h]

theorem less_step_exact (L : NumLaws) (z u a b : Nat) :
 evalCode lessStep (a4 z u a b)=(if B a u.size=B b u.size then z else B b u.size) := by
 let t : Term 4 := bitT (.var 2) (lenT (.var 1))
 let w : Term 4 := bitT (.var 3) (lenT (.var 1))
 let x:=a4 z u a b
 change evalTerm (chooseT (eqBitT t w) (.var 0) w) x=_
 have ht : evalTerm t x=B a u.size := bit_B L _ _ _
 have hw : evalTerm w x=B b u.size := bit_B L _ _ _
 have he : evalTerm (eqBitT t w) x=(if B a u.size=B b u.size then 1 else 0) := by
   rw [eqbit_exact _ _ _ (ht ▸ B_bit _ _) (hw ▸ B_bit _ _),ht,hw]
 have hb : evalTerm (eqBitT t w) x≤1 := by rw [he];split <;> omega
 rw [choose_value _ _ _ _ hb,he,hw]
 change (if (if B a u.size=B b u.size then 1 else 0)=1 then z else B b u.size)=_
 split <;> simp_all

theorem low_compare_step (a b i : Nat) :
 (if B a i=B b i then (if a%2^i<b%2^i then 1 else 0) else B b i) =
 (if a%2^(i+1)<b%2^(i+1) then 1 else 0) := by
 rw [low_bit_step a i,low_bit_step b i]
 have ha : a%2^i<2^i := Nat.mod_lt _ (Nat.pow_pos (by decide))
 have hb : b%2^i<2^i := Nat.mod_lt _ (Nat.pow_pos (by decide))
 have hA : B a i=0 ∨ B a i=1 := by unfold B;omega
 have hB : B b i=0 ∨ B b i=1 := by unfold B;omega
 rcases hA with hA|hA <;> rcases hB with hB|hB <;> simp [hA,hB] <;> omega

theorem less_scan_exact (L : NumLaws) (a b y : Nat) :
 evalCode lessScan (a3 y a b)=(if a%2^y.size<b%2^y.size then 1 else 0) := by
 induction y using Nat.strongRecOn with
 | ind y ih =>
   by_cases hy:y=0
   · subst y
     change recValue _ _ _ _ _ 0=_
     rw [recValue,dif_pos rfl,L.size0]
     simp [evalCode,evalTerm,C0,C1,capValue,Nat.mod_one]
   · have lt:y/2<y:=by omega
     have hrec:=ih (y/2) lt
     change recValue (evalCode (.compose C0)) (evalCode lessStep) (evalCode lessStep)
         (evalCode (.compose C1)) (a2 a b) y=_
     rw [recValue,dif_neg hy,ite_self]
     change capValue (evalCode lessStep (a4 (evalCode lessScan (a3 (y/2) a b)) (y/2) a b)) 1=_
     rw [less_step_exact L,hrec,low_compare_step,L.half y hy]
     apply capValue_eq
     split <;> omega

theorem less_code_exact (L : NumLaws) (a b : Nat) :
 evalCode lessCode (a2 a b)=(if a<b then 1 else 0) := by
 let y:=a+b+1
 have he : evalCode lessCode (a2 a b)=evalCode lessScan (a3 y a b) := by
   change evalCode lessScan _=evalCode lessScan _
   congr 1
   funext j
   cases j using Fin.cases with
   | zero=>rfl
   | succ j=>cases j using Fin.cases <;> rfl
 rw [he,less_scan_exact L]
 have ha : a<2^y.size := Nat.lt_of_le_of_lt (by dsimp [y];omega) (L.upper y)
 have hb : b<2^y.size := Nat.lt_of_le_of_lt (by dsimp [y];omega) (L.upper y)
 rw [Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]

def MaskSat (c a : Nat) : Prop := ∃ i, B c i=1 ∧ B a (i/2)=i%2

theorem bit_within (L : NumLaws) {a y i : Nat} (hle : a≤y) (h : B a i=1) :
 i<y.size := by
 by_cases hi : i<y.size
 · exact hi
 · have hp : 2^y.size≤2^i := Nat.pow_le_pow_right (by decide) (by omega)
   have hlt : a<2^i := Nat.lt_of_lt_of_le (Nat.lt_of_le_of_lt hle (L.upper y)) hp
   unfold B at h
   rw [Nat.div_eq_of_lt hlt] at h
   contradiction

theorem weak_preserves_sat (L : NumLaws) (c d a : Nat)
 (hw : evalCode weakCode (a2 c d)=1) (hc : MaskSat c a) : MaskSat d a := by
 obtain ⟨i,hi,ha⟩:=hc
 have hh: i<c.size:=bit_within L (Nat.le_refl c) hi
 exact ⟨i,(weak_code_iff L c d).mp hw i hh hi,ha⟩

theorem flip_div (p : Nat) : flipNum p/2=p/2 := by unfold flipNum;omega
theorem flip_parity (p : Nat) : flipNum p%2≠p%2 := by
 unfold flipNum
 omega
theorem dropped_bound (a p i : Nat) : dropped a p i≤1 := by unfold dropped;split;omega;exact B_bit _ _

theorem res_preserves_sat (L : NumLaws) (c d r p a : Nat)
 (hr : evalCode resCode (a4 c d r p)=1) (hc : MaskSat c a) (hd : MaskSat d a) :
 MaskSat r a := by
 obtain ⟨i,hi,ha⟩:=hc
 obtain ⟨j,hj,hb⟩:=hd
 have hrows:∀ k<(c+d+r+1).size,B r k=resBit c d p k :=
   ((res_code_iff L c d r p).mp hr).2.2
 by_cases hpi : i=p
 · by_cases hpj : j=flipNum p
   · subst i
     subst j
     rw [flip_div] at hb
     exact False.elim (flip_parity p (hb.symm.trans ha))
   · have hwidth : j<(c+d+r+1).size := bit_within L (by omega) hj
     refine ⟨j,?_,hb⟩
     rw [hrows j hwidth]
     unfold resBit
     have hdb : dropped d (flipNum p) j=1 := by simp [dropped,hpj,hj]
     rw [hdb]
     have hbound:=dropped_bound c p j
     omega
 · have hwidth : i<(c+d+r+1).size := bit_within L (by omega) hi
   refine ⟨i,?_,ha⟩
   rw [hrows i hwidth]
   unfold resBit
   have hcb : dropped c p i=1 := by simp [dropped,hpi,hi]
   rw [hcb]
   have hbound:=dropped_bound d (flipNum p) i
   omega

#print axioms bit_within
#print axioms weak_preserves_sat
#print axioms flip_div
#print axioms flip_parity
#print axioms dropped_bound
#print axioms res_preserves_sat
#print axioms choose_value
#print axioms less_step_exact
#print axioms low_compare_step
#print axioms less_scan_exact
#print axioms less_code_exact
#print axioms flip_term
#print axioms drop_term
#print axioms res_step_exact
#print axioms res_scan_iff
#print axioms res_code_iff
#print axioms weak_step_exact
#print axioms weak_code_iff
#print axioms eq_code_bound
#print axioms eq_code_value
#print axioms eq_term_value
#print axioms B_bit
#print axioms bit_B
#print axioms mul_one_iff
#print axioms cap_one_iff
#print axioms flag_scan
#print axioms eq_step_exact
#print axioms eq_scan_iff
#print axioms low_eq_of_bits
#print axioms eq_code_iff
#print axioms low_bit_step
#print axioms low_step_exact
#print axioms low_exact
#print axioms slice_exact
end
end ATG.G2044
