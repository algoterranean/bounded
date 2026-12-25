import PaperIVRawCNF1090
import PaperIVCNFEmit1088

/-! Source clause digits generated from literal binary word comparisons.
No decoded variable ordinal is used by the actual matching scan. Offset
and row counters are unary tokens. Word lookup is a forward scan of
word boundaries, charged the full width for each visited word. -/
namespace ATG.PaperIVRawCNF1090
open scoped BigOperators
open ATG.BinaryPVCut ATG.PaperIVSeries1082.Word ATG.PaperIVCoordinate1077
open ATG.PaperIVCoordinate1087 ATG.PaperIVCoordinate1088
open ATG.PaperIVDecimalEmit1088 ATG.PaperIVCNFEmit1088
set_option linter.unusedSectionVars false

def lookupPass : Nat → List (List Bool) → List Bool × Nat
  | 0,w::_ => (w,1)
  | k+1,_::ws => let p:=lookupPass k ws; (p.1,p.2+1)
  | _,[] => ([],1)

theorem lookupPass_exact (i : Nat) (ws : List (List Bool)) :
    (lookupPass i ws).1=ws.getD i [] ∧ (lookupPass i ws).2≤ i+1 := by
  induction ws generalizing i with
  | nil=>cases i <;> simp [lookupPass,List.getD]
  | cons w ws ih=>
    cases i with
    | zero=>simp [lookupPass]
    | succ i=>obtain ⟨he,ht⟩ := ih i; simp [lookupPass,he]; omega

/-- Unary equality is a simultaneous token scan, not a binary integer
comparison. Only a finite Boolean and one bit of halt control remain. -/
def unaryEqual : Nat → Nat → Bool × Nat
  | 0,0 => (true,1)
  | i+1,j+1 => let p:=unaryEqual i j; (p.1,p.2+1)
  | _,_ => (false,1)

theorem unaryEqual_exact (i j : Nat) :
    ((unaryEqual i j).1=true ↔ i=j) ∧ (unaryEqual i j).2≤ i+1 := by
  induction i generalizing j with
  | zero=>cases j <;> simp [unaryEqual]
  | succ i ih=>
    cases j with
    | zero=>simp [unaryEqual]
    | succ j=>
      obtain ⟨he,ht⟩ := ih j
      exact ⟨by simpa [unaryEqual] using he,by simp [unaryEqual]; omega⟩

theorem literalCode_inj {n : Nat} (x y : Fin n × Bool) :
    literalCode x=literalCode y ↔ x=y := by
  constructor
  · intro h
    rcases x with ⟨i,b⟩; rcases y with ⟨j,c⟩
    cases b <;> cases c <;> simp [literalCode] at h ⊢ <;> 
      first | exact Fin.ext (by omega) | omega
  · rintro rfl; rfl

theorem code_fromCodes {n m : Nat} (l : List Nat) (hlen : l.length=m*3)
    (hb : ∀ x∈l,x<2*n) (j : Fin m) (k : Fin 3) :
    literalCode (fromCodes n m l hlen hb j k) = l.getD (3*j.val+k.val) 0 := by
  have hi : 3*j.val+k.val<l.length := by omega
  simp only [fromCodes,literalCode]
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  rw [bool_mod_two]
  omega

/-- Actual bit match to one literal at unary flattened offset 3j+k. -/
def literalPass (width : Nat) (ws : List (List Bool)) (candidate : List Bool) (j k : Nat) : Bool × Nat :=
  let w:=lookupPass (3*j+k) ws
  let c:=equalPass w.1 candidate
  (c.1,c.2+2*(width+1)*w.2+1)

theorem literalPass_exact (r : RawCNF) (hlen : r.codes.length=r.m*3)
    (hb : ∀ x∈r.codes,x<2*r.n)
    (hw : ∀ w∈r.words,w.length=2*r.n+1)
    (i : Fin r.n) (s : Bool) (j : Fin r.m) (k : Fin 3) :
    let F:=fromCodes r.n r.m r.codes hlen hb
    let width:=2*r.n+1
    let candidate:=word width (literalCode (i,s))
    ((literalPass width r.words candidate j.val k.val).1=true ↔ F j k=(i,s)) ∧
    (literalPass width r.words candidate j.val k.val).2≤
      2*(width+1)+2*(width+1)*(3*j.val+k.val+1)+1 := by
  dsimp only
  let idx := 3*j.val+k.val
  have hi : idx<r.words.length := by
    have hh : r.words.length=r.m*3 := by simpa [RawCNF.codes] using hlen
    dsimp [idx]; omega
  obtain ⟨he,ht⟩ := lookupPass_exact idx r.words
  have hval : (lookupPass idx r.words).1=r.words[idx] := by
    rw [he,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,Option.getD_some]
  have hwidth : (lookupPass idx r.words).1.length=2*r.n+1 := by
    rw [hval]; exact hw _ (List.getElem_mem hi)
  have hsmall : literalCode (i,s)<2^(2*r.n+1) :=
    (literalCode_lt (i,s)).trans (by have hh := (Nat.lt_two_pow_self : 2*r.n+1<2^(2*r.n+1));omega)
  obtain ⟨hT,hE⟩ := equalPass_exact (lookupPass idx r.words).1 (word (2*r.n+1) (literalCode (i,s))) (by rw [hwidth,word_length])
  have hcode : decodeBits (lookupPass idx r.words).1 =
      literalCode (fromCodes r.n r.m r.codes hlen hb j k) := by
    rw [hval,code_fromCodes]
    have hidx : idx<r.codes.length := by simpa [RawCNF.codes] using hi
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hidx,Option.getD_some]
    simp [RawCNF.codes]
  unfold literalPass
  constructor
  · change (equalPass (lookupPass idx r.words).1 _).1=true ↔ _
    rw [hE,hcode,decode_word_exact _ _ hsmall,literalCode_inj]
  · change (equalPass (lookupPass idx r.words).1 _).2+2*(2*r.n+1+1)*(lookupPass idx r.words).2+1≤_
    rw [hT,hwidth]
    have hm := Nat.mul_le_mul_left (2*(2*r.n+1+1)) ht
    dsimp [idx] at hm ⊢
    omega

/-- Three explicit literal scans, with a finite-control tally 0..3. -/
def clauseDigitPass (width : Nat) (ws : List (List Bool)) (candidate : List Bool) (j : Nat) : Nat × Nat :=
  let a:=literalPass width ws candidate j 0
  let b:=literalPass width ws candidate j 1
  let c:=literalPass width ws candidate j 2
  (a.1.toNat+b.1.toNat+c.1.toNat,a.2+b.2+c.2+3)

theorem clauseDigit_exact (r : RawCNF) (hlen : r.codes.length=r.m*3)
    (hb : ∀ x∈r.codes,x<2*r.n)
    (hw : ∀ w∈r.words,w.length=2*r.n+1)
    (i : Fin r.n) (s : Bool) (j : Fin r.m) :
    let F:=fromCodes r.n r.m r.codes hlen hb
    let width:=2*r.n+1
    let candidate:=word width (literalCode (i,s))
    (clauseDigitPass width r.words candidate j.val).1=
      ∑ k : Fin 3, if F j k=(i,s) then 1 else 0 := by
  dsimp only
  let F := fromCodes r.n r.m r.codes hlen hb
  let width := 2*r.n+1
  let candidate := word width (literalCode (i,s))
  have he (k : Fin 3) : (literalPass width r.words candidate j.val k.val).1.toNat=
      if F j k=(i,s) then 1 else 0 := by
    have h := (literalPass_exact r hlen hb hw i s j k).1
    change ((literalPass width r.words candidate j.val k.val).1=true ↔ F j k=(i,s)) at h
    by_cases hh : F j k=(i,s)
    · simp [h.mpr hh,hh]
    · have hh' : (literalPass width r.words candidate j.val k.val).1=false := Bool.eq_false_of_not_eq_true (fun hx=>hh (h.mp hx))
      simp [hh',hh]
  unfold clauseDigitPass
  have h0:=he (0:Fin 3)
  have h1:=he (1:Fin 3)
  have h2:=he (2:Fin 3)
  simp only [Fin.sum_univ_three]
  exact congrArg₂ (·+·) (congrArg₂ (·+·) h0 h1) h2

/-- One variable item row generated directly from binary clause bits.
CounterRun supplies the candidate literal code by actual bit additions. -/
def variableDigits (r : RawCNF) (i : Fin r.n) (s : Bool) : List Nat :=
  let candidate:=(counterRun (2*r.n+1) (2*i.val+s.toNat)).bits
  List.ofFn (fun j : Fin r.n => (unaryEqual i.val j.val).1.toNat) ++
  List.ofFn (fun j : Fin r.m => (clauseDigitPass (2*r.n+1) r.words candidate j.val).1)

theorem variableDigits_exact (r : RawCNF) (hlen : r.codes.length=r.m*3)
    (hb : ∀ x∈r.codes,x<2*r.n) (hw : ∀ w∈r.words,w.length=2*r.n+1)
    (i : Fin r.n) (s : Bool) :
    variableDigits r i s=List.ofFn (variableRow (fromCodes r.n r.m r.codes hlen hb) i s) := by
  unfold variableDigits variableRow
  have hs : 2*i.val+s.toNat<2^(2*r.n+1) :=
    (literalCode_lt (i,s)).trans (by have hh := (Nat.lt_two_pow_self : 2*r.n+1<2^(2*r.n+1));omega)
  rw [(counterRun_exact (2*r.n+1) (2*i.val+s.toNat) (by omega) hs).1]
  rw [List.ofFn_add]
  apply congrArg₂ List.append
  · congr 1
    funext j
    change (unaryEqual i.val j.val).1.toNat = variableRow (fromCodes r.n r.m r.codes hlen hb) i s (Fin.castAdd r.m j)
    rw [variableRow,Fin.addCases_left]
    have h := (unaryEqual_exact i.val j.val).1
    by_cases hh : i=j
    · subst j; simp [h.mpr rfl]
    · have hn : (unaryEqual i.val j.val).1=false := Bool.eq_false_of_not_eq_true (fun hx=>hh (Fin.ext (h.mp hx)))
      simp [hn,hh]
  · congr 1
    funext j
    rw [Fin.addCases_right]
    exact clauseDigit_exact r hlen hb hw i s j

def slackDigits (n m : Nat) (i : Fin m) (d : Nat) : List Nat :=
  List.replicate n 0 ++ List.ofFn (fun j : Fin m => if (unaryEqual j.val i.val).1 then d else 0)

theorem slackDigits_exact (n m : Nat) (i : Fin m) (d : Nat) :
    slackDigits n m i d = List.ofFn (slackRow (n:=n) i d) := by
  unfold slackDigits slackRow
  rw [List.ofFn_add]
  apply congrArg₂ List.append
  · apply List.ext_getElem
    · simp
    · intro j hj hj'
      simp only [List.getElem_replicate,List.getElem_ofFn]
      change 0=slackRow (n:=n) i d (Fin.castAdd m ⟨j,by simpa using hj⟩)
      rw [slackRow,Fin.addCases_left]
  · congr 1
    funext j
    rw [Fin.addCases_right]
    have h := (unaryEqual_exact j.val i.val).1
    by_cases hh : j=i
    · subst j; simp [h.mpr rfl]
    · have hn : (unaryEqual j.val i.val).1=false := Bool.eq_false_of_not_eq_true (fun hx=>hh (Fin.ext (h.mp hx)))
      simp [hn,hh]

def rawDigits (r : RawCNF) (i : Fin ((r.n+r.n)+(r.m+r.m))) : List Nat :=
  Fin.addCases (Fin.addCases (fun j=>variableDigits r j true) (fun j=>variableDigits r j false))
    (Fin.addCases (fun j=>slackDigits r.n r.m j 1) (fun j=>slackDigits r.n r.m j 2)) i

theorem rawDigits_exact (r : RawCNF) (hlen : r.codes.length=r.m*3)
    (hb : ∀ x∈r.codes,x<2*r.n) (hw : ∀ w∈r.words,w.length=2*r.n+1)
    (i : Fin ((r.n+r.n)+(r.m+r.m))) :
    rawDigits r i=List.ofFn (rows (fromCodes r.n r.m r.codes hlen hb) i) := by
  refine Fin.addCases ?_ ?_ i
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a; simpa [rawDigits,rows,Fin.addCases_right] using variableDigits_exact r hlen hb hw a true
    · intro a
      simpa only [rawDigits,rows,Fin.addCases_left,Fin.addCases_right] using variableDigits_exact r hlen hb hw a false
  · intro j
    refine Fin.addCases ?_ ?_ j
    · intro a; simpa [rawDigits,rows,Fin.addCases_right] using slackDigits_exact r.n r.m a 1
    · intro a
      simpa only [rawDigits,rows,Fin.addCases_left,Fin.addCases_right] using slackDigits_exact r.n r.m a 2

/-- Actual bit-generated rows fed into the already verified decimal
Horner emitter, preserving its literal serialization. -/
def rawEmitted (r : RawCNF) : List Bool :=
  unary (4*(r.n+r.m)+1) ++ unary (4*(r.n+r.m)+1) ++ unary ((r.n+r.n)+(r.m+r.m)) ++
  (targetRun r.n r.m).bits ++
  (List.ofFn (fun i=> (decimalRun (4*(r.n+r.m)+1) (rawDigits r i)).bits)).flatten

theorem rawEmitted_exact (r : RawCNF) (hlen : r.codes.length=r.m*3)
    (hb : ∀ x∈r.codes,x<2*r.n) (hw : ∀ w∈r.words,w.length=2*r.n+1) :
    rawEmitted r=cnfBits (fromCodes r.n r.m r.codes hlen hb) := by
  rw [← emitted_exact]
  unfold rawEmitted emitted rowRun
  have h : (fun i=> (decimalRun (4*(r.n+r.m)+1) (rawDigits r i)).bits)=
      fun i=> (decimalRun (4*(r.n+r.m)+1)
        (List.ofFn (rows (fromCodes r.n r.m r.codes hlen hb) i))).bits := by
    funext i; rw [rawDigits_exact r hlen hb hw]
  rw [h]

#print axioms lookupPass_exact
#print axioms unaryEqual_exact
#print axioms literalCode_inj
#print axioms code_fromCodes
#print axioms literalPass_exact
#print axioms clauseDigit_exact
#print axioms variableDigits_exact
#print axioms slackDigits_exact
#print axioms rawDigits_exact
#print axioms rawEmitted_exact
end ATG.PaperIVRawCNF1090
