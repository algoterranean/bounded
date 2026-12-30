namespace R2145
open ATG.BinaryPVFormation R2121
def bnum (b : Bool) : Nat := if b then 1 else 0
def bitT {p : Nat} (n i : Term p) : Term p := unary parityCode (mspT n i)
def bitN (n i : Nat) : Nat := (n >>> i)%2

-- Actual intrinsic append to a little-endian marked binary word: if z
-- ends at its unique high marker, append b immediately before new marker.
def appendCode : Code 2 := .compose
  (addT (.var 0) (mulT (succT (.var 1))
    (mspT (binary .smash (.var 0) C1) C1)))
def appendN (z b : Nat) : Nat := z+(b+1)*((2^z.size) >>> 1)

theorem appendCode_exact (z b : Nat) :
    evalCode appendCode (push z (fun _=>b))=appendN z b := by
  change z+(b+1)*(2^(z.size*Nat.size 1) >>> 1)=_
  simp [appendN,show Nat.size 1=1 by decide]

theorem appendMarked (w : Word) (b : Bool) :
    appendN (wordNum (w++[true])) (bnum b)=wordNum (w++[b,true]) := by
  unfold appendN
  rw [markedSize, Nat.shiftRight_eq_div_pow,Nat.pow_succ,show 2^1=2 by decide]
  have hp : (2^w.length*2)/2=2^w.length := by omega
  rw [hp,wordNumAppend,wordNumAppend]
  cases b <;> simp [bnum,wordNum] <;> omega

def readBit (n i : Nat) : Bool := n.testBit i
theorem bitN_exact (n i : Nat) : bitN n i=bnum (readBit n i) := by
  unfold bitN readBit bnum
  rw [Nat.testBit_eq_decide_div_mod_eq,Nat.shiftRight_eq_div_pow]
  cases h : n / 2^i % 2 with
  | zero => rfl
  | succ k =>
    have hb : n / 2^i % 2 < 2 := Nat.mod_lt _ (by decide)
    have hk : k=0 := by omega
    subst k
    rfl

-- One step and one explicit cap of actual notation recursion. The paid
-- carrier is always first argument, standard source inputs follow it.
def foldCode {p : Nat} (g : Code p) (s : Code (p+2)) (cap : Code (p+1)) : Code (p+1) :=
  .notation g s s cap
theorem foldRec {p : Nat} (g : Code p) (s : Code (p+2)) (cap : Code (p+1))
    (x : Args p) (y : Nat) (hy : y≠0) :
    evalCode (foldCode g s cap) (push y x)=capValue
      (evalCode s (push (evalCode (foldCode g s cap) (push (y/2) x)) (push (y/2) x)))
      (evalCode cap (push y x)) := by
  change recValue (evalCode g) (evalCode s) (evalCode s) (evalCode cap)
    (tail (push y x)) (push y x 0)=_
  rw [R2137.push_tail,R2137.push_zero,recValue,dif_neg hy]
  simp only [ite_self]
  rfl

theorem foldZero {p : Nat} (g : Code p) (s : Code (p+2)) (cap : Code (p+1)) (x : Args p) :
    evalCode (foldCode g s cap) (push 0 x)=capValue (evalCode g x) (evalCode cap (push 0 x)) := by
  change recValue (evalCode g) (evalCode s) (evalCode s) (evalCode cap)
    (tail (push 0 x)) (push 0 x 0)=_
  rw [R2137.push_tail,R2137.push_zero,recValue,dif_pos rfl]

-- Prefix popcount of selected raw names from the exact paid width.
def countStep : Code 3 := .compose (addT (.var 0) (bitT (.var 2) (lenT (.var 1))))
def countCode : Code 2 := foldCode (.compose C0) countStep (.compose (lenT (.var 0)))
def countN (m : Nat) : Nat → Nat
 | 0 => 0
 | i+1 => countN m i + bitN m i

theorem countBound (m i : Nat) : countN m i ≤ i := by
  induction i with
  | zero => exact Nat.le_refl _
  | succ i ih => unfold countN bitN; have h := Nat.mod_lt (m >>> i) (by decide : 0<2); omega

theorem countStep_exact (z u m : Nat) : evalCode countStep (push z (push u (fun _=>m)))=z+bitN m u.size := by
  change z+ev1 parityCode (m >>> u.size)=_
  rw [parityExact]; rfl

theorem countExact (m y : Nat) :
    evalCode countCode (push y (fun _=>m))=countN m y.size := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy : y=0
    · subst y; simp only [countCode,foldZero]; rfl
    rw [countCode,foldRec _ _ _ _ _ hy]
    change capValue (evalCode countStep (push (evalCode countCode (push (y/2) (fun _=>m))) (push (y/2) (fun _=>m)))) y.size=_
    rw [countStep_exact,ih (y/2) (by omega),R2137.sizeHalf y hy]
    rw [←countN]
    exact capValue_eq (countBound m _)

def vars2 (m w : Nat) : Args 2 := push m (fun _=>w)
def lengthCap : Code 3 := .compose (mulT C2 (binary .smash (.var 0) C1))
def gatherStep : Code 4 := .compose
  (addT
    (mulT (bitT (.var 2) (lenT (.var 1)))
      (binary appendCode (.var 0) (bitT (.var 3) (lenT (.var 1)))))
    (mulT (unary parityCode (succT (bitT (.var 2) (lenT (.var 1))))) (.var 0)))
def gatherCode : Code 3 := foldCode (.compose C1) gatherStep lengthCap

def scatterStep : Code 4 := .compose
  (binary appendCode (.var 0)
    (mulT (bitT (.var 2) (lenT (.var 1)))
      (bitT (.var 3) (binary countCode (.var 1) (.var 2)))))
def scatterCode : Code 3 := foldCode (.compose C1) scatterStep lengthCap

def gatherPayload (m w : Nat) : Nat→Word
 | 0 => []
 | i+1 => gatherPayload m w i ++ (if readBit m i then [readBit w i] else [])
def scatterPayload (m w : Nat) : Nat→Word
 | 0 => []
 | i+1 => scatterPayload m w i ++ [readBit m i && readBit w (countN m i)]

theorem gatherLength (m w i : Nat) : (gatherPayload m w i).length=countN m i := by
  induction i with
  | zero=>rfl
  | succ i ih=>rw [gatherPayload,countN,List.length_append,ih,bitN_exact]; cases readBit m i <;> rfl
theorem scatterLength (m w i : Nat) : (scatterPayload m w i).length=i := by
  induction i with
  | zero=>rfl
  | succ i ih=>simp [scatterPayload,ih]

theorem payloadCap (p : Word) (n : Nat) (h : p.length≤n) :
    wordNum (p++[true])≤2*2^n := by
  have hh:=numBound (p++[true])
  simp only [List.length_append,List.length_singleton,Nat.pow_succ] at hh
  have hp : 2^p.length≤2^n := Nat.pow_le_pow_right (by decide) h
  omega

theorem lengthCap_exact (y m w : Nat) :
    evalCode lengthCap (push y (vars2 m w))=2*2^y.size := by
  change 2*2^(y.size*Nat.size 1)=_
  simp [show Nat.size 1=1 by decide]

theorem gatherStep_exact (z u m w : Nat) :
    evalCode gatherStep (push z (push u (vars2 m w))) =
      if readBit m u.size then appendN z (bnum (readBit w u.size)) else z := by
  change ev1 parityCode (m >>> u.size) *
      evalCode appendCode (push z (fun _=>ev1 parityCode (w >>> u.size)))+
    ev1 parityCode (ev1 parityCode (m >>> u.size)+1)*z=_
  rw [parityExact,parityExact,appendCode_exact,parityExact]
  change bitN m u.size * appendN z (bitN w u.size)+(bitN m u.size+1)%2*z=_
  rw [bitN_exact,bitN_exact w]
  cases readBit m u.size <;> simp [bnum]

theorem scatterStep_exact (z u m w : Nat) :
    evalCode scatterStep (push z (push u (vars2 m w))) =
      appendN z (bnum (readBit m u.size && readBit w (countN m u.size))) := by
  change evalCode appendCode (push z (fun _=>ev1 parityCode (m >>> u.size)*
    ev1 parityCode (w >>> evalCode countCode (push u (fun _=>m)))))=_
  rw [appendCode_exact,countExact,parityExact,parityExact]
  change appendN z (bitN m u.size * bitN w (countN m u.size))=_
  rw [bitN_exact,bitN_exact w]
  cases readBit m u.size <;> cases readBit w (countN m u.size) <;> rfl

theorem gatherExact (m w y : Nat) :
    evalCode gatherCode (push y (vars2 m w))=wordNum (gatherPayload m w y.size++[true]) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy : y=0
    · subst y; rw [gatherCode,foldZero,lengthCap_exact]; rfl
    rw [gatherCode,foldRec _ _ _ _ _ hy]
    change capValue (evalCode gatherStep (push (evalCode gatherCode (push (y/2) (vars2 m w))) (push (y/2) (vars2 m w)))) _=_
    rw [gatherStep_exact,ih (y/2) (by omega),lengthCap_exact,R2137.sizeHalf y hy]
    have h : (if readBit m (y/2).size then appendN (wordNum (gatherPayload m w (y/2).size++[true])) (bnum (readBit w (y/2).size)) else wordNum (gatherPayload m w (y/2).size++[true]))=
      wordNum (gatherPayload m w ((y/2).size+1)++[true]) := by
      rw [gatherPayload]; split <;> simp_all [appendMarked,List.append_assoc]
    rw [h]
    apply capValue_eq
    apply payloadCap
    rw [gatherLength]
    exact countBound _ _

theorem scatterExact (m w y : Nat) :
    evalCode scatterCode (push y (vars2 m w))=wordNum (scatterPayload m w y.size++[true]) := by
  induction y using Nat.strongRecOn with
  | ind y ih =>
    by_cases hy : y=0
    · subst y; rw [scatterCode,foldZero,lengthCap_exact]; rfl
    rw [scatterCode,foldRec _ _ _ _ _ hy]
    change capValue (evalCode scatterStep (push (evalCode scatterCode (push (y/2) (vars2 m w))) (push (y/2) (vars2 m w)))) _=_
    rw [scatterStep_exact,ih (y/2) (by omega),lengthCap_exact,R2137.sizeHalf y hy,appendMarked]
    have hh := payloadCap (scatterPayload m w ((y/2).size+1)) ((y/2).size+1) (by simp [scatterLength])
    simpa only [scatterPayload,List.append_assoc] using (capValue_eq hh)

#print axioms appendMarked
#print axioms countExact
#print axioms gatherExact
#print axioms scatterExact


-- Recover the exact chronological bit of a scattered marked witness.
theorem scatterBit (m w n i : Nat) (hi : i<n) :
    readBit (wordNum (scatterPayload m w n++[true])) i =
      (readBit m i && readBit w (countN m i)) := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases h : i=n
    · subst i
      have hl := scatterLength m w n
      unfold readBit at *
      rw [scatterPayload,List.append_assoc]
      rw [bitExact _ _ (by simp [hl])]
      rw [List.getElem_append_right (by omega)]
      simp [hl,readBit]
    · have hh : i<n := by omega
      have hl := scatterLength m w n
      unfold readBit at *
      rw [scatterPayload,List.append_assoc]
      rw [bitExact _ _ (by simp [hl]; omega)]
      rw [List.getElem_append_left (by omega)]
      rw [bitExact _ _ (by simp [hl]; omega)] at ih
      rw [List.getElem_append_left (by omega)] at ih
      exact ih hh

def prefixPayload (w : Nat) : Nat→Word
 | 0=>[]
 | i+1=>prefixPayload w i++[readBit w i]

theorem gatherScatterPrefix (m w n i : Nat) (h : i≤n) :
    gatherPayload m (wordNum (scatterPayload m w n++[true])) i =
      prefixPayload w (countN m i) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [gatherPayload,countN,ih (by omega)]
    rw [bitN_exact]
    by_cases hm : readBit m i=true
    · rw [hm,if_pos rfl,scatterBit m w n i (by omega),hm]
      rfl
    · have hf : readBit m i=false := by
        cases hb : readBit m i with
        | false=>rfl
        | true=>exact False.elim (hm hb)
      simp [hf,bnum]

theorem prefixWord (w : Word) (i : Nat) (h : i≤w.length) :
    prefixPayload (wordNum (w++[true])) i=w.take i := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [prefixPayload,ih (by omega)]
    unfold readBit
    rw [bitExact _ _ (by simp; omega)]
    rw [List.getElem_append_left (by omega)]
    rw [List.take_succ_eq_append_getElem (by omega)]

theorem gatherScatterMarked (m n : Nat) (w : Word) (h : w.length=countN m n) :
    wordNum (gatherPayload m (wordNum (scatterPayload m (wordNum (w++[true])) n++[true])) n++[true])=
      wordNum (w++[true]) := by
  rw [gatherScatterPrefix _ _ _ _ (Nat.le_refl n),←h,prefixWord _ _ (Nat.le_refl _)]
  simp

#print axioms scatterBit
#print axioms gatherScatterPrefix
#print axioms prefixWord
#print axioms gatherScatterMarked


-- The rank (prefix popcount) of a surviving raw variable is its new dense
-- zero-based coordinate. The gathered assignment carries exactly that bit.
theorem gatherSelectedBit (m w n j : Nat) (hj : j<n) (hm : readBit m j=true) :
    readBit (wordNum (gatherPayload m w n++[true])) (countN m j)=readBit w j := by
  induction n with
  | zero=>omega
  | succ n ih=>
    by_cases h : j=n
    · subst j
      have hl := gatherLength m w n
      unfold readBit at *
      rw [gatherPayload]
      rw [show readBit m n=true from hm,if_pos rfl,List.append_assoc]
      rw [bitExact _ _ (by simp [hl])]
      rw [List.getElem_append_right (by omega)]
      simp [hl,readBit]
    · have hh : j<n := by omega
      have hk : countN m j < countN m n := by
        obtain ⟨k,hk⟩ := Nat.exists_eq_add_of_le (show j+1≤n by omega)
        have hs : ∀ k, countN m (j+1) ≤ countN m (j+1+k) := by
          intro k; induction k with
          | zero=>simp
          | succ k ih=>
            rw [Nat.add_succ]
            change countN m (j+1)≤countN m (j+1+k)+bitN m (j+1+k)
            exact Nat.le_trans ih (Nat.le_add_right _ _)
        have h0 : countN m (j+1)=countN m j+1 := by rw [countN,bitN_exact,hm]; rfl
        have h1 := hs k
        rw [hk]
        omega
      have hl := gatherLength m w n
      have he := ih hh
      unfold readBit at *
      rw [bitExact _ _ (by simp [hl]; omega),List.getElem_append_left (by omega)] at he
      rw [gatherPayload,List.append_assoc]
      rw [bitExact _ _ (by simp [hl]; omega),List.getElem_append_left (by omega)]
      exact he

theorem gatherScatterCode (m y : Nat) (w : Word) (h : w.length=countN m y.size) :
    evalCode gatherCode (push y (vars2 m
      (evalCode scatterCode (push y (vars2 m (wordNum (w++[true])))))))=wordNum (w++[true]) := by
  rw [scatterExact,gatherExact]
  exact gatherScatterMarked _ _ _ h

#print axioms gatherSelectedBit
#print axioms gatherScatterCode


theorem projectBit (m w y j : Nat) (h : j<y.size) (hs : readBit m j=true) :
    readBit (evalCode gatherCode (push y (vars2 m w))) (countN m j)=readBit w j := by
  rw [gatherExact]
  exact gatherSelectedBit m w y.size j h hs
theorem liftBit (m a y j : Nat) (h : j<y.size) :
    readBit (evalCode scatterCode (push y (vars2 m a))) j =
      (readBit m j && readBit a (countN m j)) := by
  rw [scatterExact]
  exact scatterBit m a y.size j h
theorem projectWidth (m w y : Nat) :
    (evalCode gatherCode (push y (vars2 m w))).size=countN m y.size+1 := by
  rw [gatherExact,markedSize,gatherLength]
theorem liftWidth (m a y : Nat) :
    (evalCode scatterCode (push y (vars2 m a))).size=y.size+1 := by
  rw [scatterExact,markedSize,scatterLength]

abbrev Clause := List (Nat×Bool)
def dense (m : Nat) (c : Clause) : Clause := c.map (fun l=>(countN m l.1,l.2))
def satClause (a : Nat) (c : Clause) : Prop := ∃ l∈c,readBit a l.1=l.2

theorem actualProjectClause (m w y : Nat) (c : Clause)
    (live : ∀ l∈c, l.1<y.size ∧ readBit m l.1=true) :
    satClause w c → satClause (evalCode gatherCode (push y (vars2 m w))) (dense m c) := by
  rintro ⟨l,hl,hv⟩
  exact ⟨(countN m l.1,l.2),List.mem_map.mpr ⟨l,hl,rfl⟩,
    (projectBit m w y l.1 (live l hl).1 (live l hl).2).trans hv⟩

theorem actualLiftClause (m a y : Nat) (c : Clause)
    (live : ∀ l∈c, l.1<y.size ∧ readBit m l.1=true) :
    satClause a (dense m c) → satClause (evalCode scatterCode (push y (vars2 m a))) c := by
  rintro ⟨l,hl,hv⟩
  obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hl
  refine ⟨j,hj,?_⟩
  rw [liftBit m a y j.1 (live j hj).1,(live j hj).2]
  exact hv

#print axioms projectBit
#print axioms liftBit
#print axioms projectWidth
#print axioms liftWidth
#print axioms actualProjectClause
#print axioms actualLiftClause
#eval evalCode gatherCode (push 8 (vars2 5 29))
#eval evalCode scatterCode (push 8 (vars2 5 7))


abbrev CNF := List Clause
def satCNF (a : Nat) (f : CNF) : Prop := ∀ c∈f,satClause a c

theorem sameClause (a : Nat) (c d : Clause) (h : ∀ l,l∈c↔l∈d) :
    satClause a c ↔ satClause a d := by
  constructor <;> rintro ⟨l,hl,hv⟩
  · exact ⟨l,(h l).mp hl,hv⟩
  · exact ⟨l,(h l).mpr hl,hv⟩
theorem tautClause (a : Nat) (c : Clause) (j : Nat)
    (h0 : (j,false)∈c) (h1 : (j,true)∈c) : satClause a c := by
  cases h : readBit a j
  · exact ⟨(j,false),h0,h⟩
  · exact ⟨(j,true),h1,h⟩

-- A certified normalization removes only tautology/duplicate clauses
-- (with literal membership invariance) and gives the exact live mask.
-- Both directions use the ACTUAL formed numeric witness map.
theorem projectCanonical (m w y : Nat) (raw kept : CNF)
    (live : ∀ c∈kept,∀ l∈c,l.1<y.size ∧ readBit m l.1=true)
    (origin : ∀ c∈kept, ∃ d∈raw,∀ l,l∈d↔l∈c) :
    satCNF w raw → satCNF (evalCode gatherCode (push y (vars2 m w))) (kept.map (dense m)) := by
  intro hw c hc
  obtain ⟨d,hd,rfl⟩:=List.mem_map.mp hc
  obtain ⟨e,he,hm⟩:=origin d hd
  exact actualProjectClause m w y d (live d hd) ((sameClause w e d hm).mp (hw e he))

theorem liftCanonical (m a y : Nat) (raw kept : CNF)
    (live : ∀ c∈kept,∀ l∈c,l.1<y.size ∧ readBit m l.1=true)
    (cover : ∀ d∈raw, (∃ j,(j,false)∈d ∧ (j,true)∈d) ∨
      ∃ c∈kept,∀ l,l∈c↔l∈d) :
    satCNF a (kept.map (dense m)) → satCNF (evalCode scatterCode (push y (vars2 m a))) raw := by
  intro ha d hd
  rcases cover d hd with ht | hc
  · obtain ⟨j,h0,h1⟩:=ht
    exact tautClause _ _ _ h0 h1
  · obtain ⟨c,hcm,hm⟩:=hc
    have hs:=actualLiftClause m a y c (live c hcm) (ha (dense m c) (List.mem_map.mpr ⟨c,hcm,rfl⟩))
    exact (sameClause _ _ _ hm).mp hs

#print axioms sameClause
#print axioms tautClause
#print axioms projectCanonical
#print axioms liftCanonical

end R2145
