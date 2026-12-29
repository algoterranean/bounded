import TraceQuery
namespace G2444
open G2436 ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVCut
open ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect ATG.BinaryPVCompare ATG.NativeSharpCode2428
open PNP.TM PNP.Strings PNP.Complexity
noncomputable section
local instance (P : Prop) : Decidable P := Classical.propDecidable P

/-- Relative stack slot, treating absent positions as blank (digit zero).
This is precisely the padded zipper convention of L2445's local rows. -/
def slotDigit {n} (a j : Term n) : Term n := modTerm (ms a (mul two j)) (numTerm 4)

theorem slotDigit_exact {n} (a j : Term n) (x : Args n) :
 evalTerm (slotDigit a j) x=(evalTerm a x/4^(evalTerm j x))%4 := by
 rw [slotDigit,modTerm_exact,numTerm_exact]
 change (evalTerm a x / 2^(2*evalTerm j x))%4=_
 rw [Nat.pow_mul]

theorem stack_digit (s : List Symbol) (j : Nat) :
 (stack s/4^j)%4=sym (s[j]?.getD .blank) := by
 induction j generalizing s with
 | zero =>
   cases s with
   | nil => rfl
   | cons a r =>
     simp only [pow_zero,Nat.div_one,List.getElem?_cons_zero,Option.getD_some,stack]
     change (sym a+4*stack r)%4=sym a
     rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (sym_lt a)]
 | succ j ih =>
   cases s with
   | nil => simp [stack,sym]
   | cons a r =>
     change ((sym a+4*stack r)/4^(j+1))%4=sym (r[j]?.getD .blank)
     rw [pow_succ',←Nat.div_div_eq_div_mul,Nat.add_mul_div_left _ _ (by decide),
       Nat.div_eq_of_lt (sym_lt a),Nat.zero_add]
     exact ih r

/-- The exact local row layout: k+2 state booleans, four head booleans,
then B padded left slots and B padded right slots with four one-hot
symbol booleans per slot. -/
def rowWidth (k B : Nat) : Nat := k+6+8*B

def rowTruth {k} (B : Nat) (cfg : Config k) (i : Nat) : Prop :=
 if i<k+2 then stateNum cfg.state=i
 else if i<k+6 then sym cfg.tape.head=i-(k+2)
 else if i<k+6+4*B then
   sym (cfg.tape.left[(i-(k+6))/4]?.getD .blank)=(i-(k+6))%4
 else
   sym (cfg.tape.right[(i-(k+6+4*B))/4]?.getD .blank)=(i-(k+6+4*B))%4

def rowBit {n k} (tm : TM k) (p : Polynomial)
 (a j B i : Term n) : Term n :=
 let leftBase:=numTerm (k+6)
 let rightBase:=add leftBase (mul (numTerm 4) B)
 let leftCol:=subTerm i leftBase
 let rightCol:=subTerm i rightBase
 let four:=numTerm 4
 chooseT (ltT i (numTerm (k+2)))
   (eqT (traceField tm p a j 0) i)
   (chooseT (ltT i leftBase)
     (eqT (traceField tm p a j 1) (subTerm i (numTerm (k+2))))
     (chooseT (ltT i rightBase)
       (eqT (slotDigit (traceField tm p a j 2) (divTerm leftCol four)) (modTerm leftCol four))
       (eqT (slotDigit (traceField tm p a j 3) (divTerm rightCol four)) (modTerm rightCol four))))

theorem rowBit_exact {n k} (tm : TM k) (p : Polynomial)
 (a j B i : Term n) (x : Args n) (raw : BitString)
 (ha : evalTerm a x=markNum raw) (hj : evalTerm j x≤p.eval raw.length) :
 evalTerm (rowBit tm p a j B i) x=boolNum
    (rowTruth (evalTerm B x) (steps tm (initConfig tm raw) (evalTerm j x)) (evalTerm i x)) := by
 let cfg:=steps tm (initConfig tm raw) (evalTerm j x)
 have hf:=traceField_exact tm p a j x raw ha hj
 unfold rowBit
 rw [chooseTerm_exact,lt_exact,numTerm_exact]
 by_cases h0:evalTerm i x<k+2
 · rw [show boolNum (evalTerm i x<k+2)=1 from (boolNum_true _).mpr h0,if_neg (by decide)]
   rw [eqT_value,hf 0]
   change (if stateNum cfg.state=evalTerm i x then 1 else 0)=_
   simp [rowTruth,cfg,h0,boolNum_if]
 · rw [show boolNum (evalTerm i x<k+2)=0 from (boolNum_false _).mpr h0,if_pos rfl,
       chooseTerm_exact,lt_exact,numTerm_exact]
   by_cases h1:evalTerm i x<k+6
   · rw [show boolNum (evalTerm i x<k+6)=1 from (boolNum_true _).mpr h1,if_neg (by decide)]
     rw [eqT_value,hf 1,subTerm_exact,numTerm_exact]
     change (if sym cfg.tape.head=evalTerm i x-(k+2) then 1 else 0)=_
     simp [rowTruth,cfg,h0,h1,boolNum_if]
   · rw [show boolNum (evalTerm i x<k+6)=0 from (boolNum_false _).mpr h1,if_pos rfl,
         chooseTerm_exact,lt_exact]
     have hbase : evalTerm (add (numTerm (k+6)) (mul (numTerm 4) B)) x=k+6+4*evalTerm B x := by
       change evalTerm (numTerm (k+6)) x+evalTerm (numTerm 4) x*evalTerm B x=_
       rw [numTerm_exact,numTerm_exact]
     rw [hbase]
     by_cases h2:evalTerm i x<k+6+4*evalTerm B x
     · rw [show boolNum (evalTerm i x<k+6+4*evalTerm B x)=1 from (boolNum_true _).mpr h2,if_neg (by decide)]
       rw [eqT_value,slotDigit_exact,hf 2,divTerm_exact,modTerm_exact,subTerm_exact,numTerm_exact,numTerm_exact]
       change (if (stack cfg.tape.left/4^((evalTerm i x-(k+6))/4))%4=(evalTerm i x-(k+6))%4 then 1 else 0)=_
       rw [stack_digit]
       simp [rowTruth,cfg,h0,h1,h2,boolNum_if]
     · rw [show boolNum (evalTerm i x<k+6+4*evalTerm B x)=0 from (boolNum_false _).mpr h2,if_pos rfl,
           eqT_value,slotDigit_exact,hf 3,divTerm_exact,modTerm_exact,subTerm_exact,hbase,numTerm_exact]
       change (if (stack cfg.tape.right/4^((evalTerm i x-(k+6+4*evalTerm B x))/4))%4=(evalTerm i x-(k+6+4*evalTerm B x))%4 then 1 else 0)=_
       rw [stack_digit]
       simp [rowTruth,cfg,h0,h1,h2,boolNum_if]

#print axioms stack_digit
#print axioms rowBit_exact
end
end G2444
