import BinaryPVBoundedInduction
import BinaryPVGrammarBits
namespace ATG.C2430
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms
open ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVBoundedInduction
open ATG.BinaryPVProof ATG.BinaryPVGrammarBits
set_option maxHeartbeats 1600000

def lowStep : Code 3 :=
  .compose (add (.var 0)
    (mul (.app bitCode ![.var 2, len (.var 1)]) (sh (.var 1) one)))
def lowCode : Code 2 :=
  .notation (.compose z) lowStep lowStep (.compose (sh (.var 0) one))

theorem mod_double (a k : Nat) :
    a % 2^(k+1) = a % 2^k + a / 2^k % 2 * 2^k := by
  rw [pow_succ]
  have h := Nat.mod_add_div (a % (2^k*2)) (2^k)
  rw [Nat.mod_mul_right_mod, Nat.mod_mul_right_div_self] at h
  rw [Nat.mul_comm (2^k)] at h
  exact h.symm

theorem lowStep_exact (r u a : Nat) :
  evalCode lowStep (push r (push u (fun _=>a))) =
  r + a / 2^u.size % 2 * 2^u.size := by
  change r + evalCode bitCode ![a,u.size] * 2^(u.size * Nat.size 1) = _
  rw [bitCode_exact, Nat.size_one, Nat.mul_one]
  rfl

theorem lowCode_exact (c a : Nat) :
  evalCode lowCode (push c (fun _=>a)) = a % 2^c.size := by
  induction c using Nat.strong_induction_on with
  | h c ih =>
    by_cases hc:c=0
    · subst c
      change recValue _ _ _ _ (tail (push 0 (fun _=>a))) 0 = _
      rw [push_tail, recValue_zero]
      · simp [evalCode,evalTerm,z,Nat.size_zero,Nat.mod_one]
      · exact Nat.zero_le _
    · have hsize:c.size=(c/2).size+1 := by simpa [msp] using size_half c hc
      have hh:=ih (c/2) (by omega)
      change recValue _ _ _ _ (tail (push c (fun _=>a))) c=_
      rw [push_tail,recValue,dif_neg hc]
      have he:recValue (evalCode (.compose z)) (evalCode lowStep) (evalCode lowStep)
        (evalCode (.compose (sh (.var 0) one))) (fun _=>a) (c/2)=a % 2^(c/2).size := by
        simpa only [lowCode,evalCode,push_zero,push_tail] using hh
      simp only [he,ite_self]
      rw [lowStep_exact, ←mod_double, ←hsize]
      apply capValue_eq
      change a % 2^c.size ≤ 2^(c.size*Nat.size 1)
      rw [Nat.size_one,Nat.mul_one]
      exact (Nat.mod_lt _ (Nat.pow_pos (by decide))).le

#print axioms lowCode_exact


mutual
def upperCode : {n:Nat} → Code n → Code n
  | _, .zero => .zero
  | _, .succ => .succ
  | _, .add => .add
  | _, .mul => .mul
  | _, .len => .len
  | _, .msp => .compose (.var 0)
  | _, .smash => .smash
  | _, .compose t => .compose (upperTerm t)
  | _, .notation _ _ _ b => upperCode b
def upperTerm : {n:Nat} → Term n → Term n
  | _, .var j => .var j
  | _, .app f ts => .app (upperCode f) (fun j => upperTerm (ts j))
end

mutual
theorem upperCode_bound : {n:Nat} → (c:Code n) → (x y:Args n) →
    (∀ j, x j ≤ y j) → evalCode c x ≤ evalCode (upperCode c) y
  | _, .zero, _, _, _ => le_rfl
  | _, .succ, _, _, h => Nat.succ_le_succ (h 0)
  | _, .add, _, _, h => Nat.add_le_add (h 0) (h 1)
  | _, .mul, _, _, h => Nat.mul_le_mul (h 0) (h 1)
  | _, .len, _, _, h => Nat.size_le_size (h 0)
  | _, .msp, x, _, h => (Nat.div_le_self (x 0) (2^(x 1))).trans (h 0)
  | _, .smash, _, _, h =>
    Nat.pow_le_pow_right (by decide) (Nat.mul_le_mul (Nat.size_le_size (h 0)) (Nat.size_le_size (h 1)))
  | _, .compose t, x, y, h => upperTerm_bound t x y h
  | _, .notation g h0 h1 b, x, y, h =>
    (notation_bound g h0 h1 b x).trans (upperCode_bound b x y h)
theorem upperTerm_bound : {n:Nat} → (t:Term n) → (x y:Args n) →
    (∀ j, x j ≤ y j) → evalTerm t x ≤ evalTerm (upperTerm t) y
  | _, .var j, _, _, h => h j
  | _, .app f ts, x, y, h => upperCode_bound f _ _ (fun j=>upperTerm_bound (ts j) x y h)
end

def evalSub {n m : Nat} (s : Sub n m) (x : Args m) : Args n :=
  fun j => evalTerm (s j) x
theorem eval_subst {n m:Nat} (s : Sub n m) (t : Term n) (x : Args m) :
    evalTerm (substTerm s t) x = evalTerm t (evalSub s x) := by
  exact (standard_value _ _).symm.trans
    ((value_subst standardStructure s t x).trans (by
      rw [standard_value]
      congr 1; funext j; exact standard_value _ _))
def substOpen {n m:Nat}(s:Sub n m):OpenFormula n→OpenFormula m
  | .falsum => .falsum
  | .eq a b => .eq (substTerm s a) (substTerm s b)
  | .le a b => .le (substTerm s a) (substTerm s b)
  | .not p => .not (substOpen s p)
  | .and p q => .and (substOpen s p) (substOpen s q)
  | .or p q => .or (substOpen s p) (substOpen s q)
  | .imp p q => .imp (substOpen s p) (substOpen s q)
theorem eval_substOpen {n m:Nat}(s:Sub n m)(p:OpenFormula n)(x:Args m):
    standardEval x (substOpen s p) ↔ standardEval (evalSub s x) p := by
  induction p <;> simp_all only [substOpen,standardEval,eval_subst]

/-- Literal existential formed-verifier predicates. -/
structure Cert {n:Nat} (P:Args n→Prop) where
  bound : Term n
  test : OpenFormula (n+1)
  exact : ∀ x, P x ↔ ∃ w ≤ evalTerm bound x, standardEval (push w x) test

def FormedNP {n:Nat} (P:Args n→Prop) : Prop := Nonempty (Cert P)

/-- This is the exact complement closure obtained *if* ordinary NP and
    the native fixed-arity formed-verifier predicates are equivalent. -/
def FormedComplement : Prop :=
  ∀ {n:Nat}(P:Args n→Prop), FormedNP P → FormedNP (fun x=>¬P x)

def lowT {n:Nat}(c w:Term n):Term n := .app lowCode ![c,w]
theorem lowT_exact {n:Nat}(c w:Term n)(x:Args n):
    evalTerm (lowT c w) x = evalTerm w x % 2^(evalTerm c x).size := by
  unfold lowT
  rw [evalTerm]
  have harg : (fun j=>evalTerm ((![c,w]:Fin 2→Term n) j) x) =
      (![evalTerm c x,evalTerm w x]:Args 2) := by
    funext j; cases j using Fin.cases
    · rfl
    · rename_i j; have hj:j=0:=Fin.eq_zero j; subst j; rfl
  rw [harg]
  have he : (![evalTerm c x,evalTerm w x]:Args 2) = push (evalTerm c x) (fun _=>evalTerm w x) := by
    funext j; cases j using Fin.cases
    · rfl
    · rename_i j; have hj: j=0 := Fin.eq_zero j; subst j; rfl
  rw [he,lowCode_exact]

def hiT {n:Nat}(c w:Term n):Term n := ms w (len c)
theorem hiT_exact {n:Nat}(c w:Term n)(x:Args n):
    evalTerm (hiT c w) x = evalTerm w x / 2^(evalTerm c x).size := rfl

/-- A polynomially represented envelope for a certificate following a
    bounded quantified y, with exact original witness decoding. -/
def certUpper {n:Nat}(t:Term n)(c:Term (n+1)):Term n :=
  substTerm (plug t) (upperTerm c)
theorem certUpper_dom {n:Nat}(t:Term n)(c:Term (n+1))(x:Args n)(y:Nat)
    (hy:y≤evalTerm t x):
    evalTerm c (push y x) ≤ evalTerm (certUpper t c) x := by
  rw [certUpper,eval_subst]
  apply upperTerm_bound
  intro j; cases j using Fin.cases
  · exact hy
  · exact le_rfl

#print axioms upperTerm_bound
#print axioms certUpper_dom

theorem eval_weaken {n:Nat}(t:Term n)(x:Args n)(a:Nat):
    evalTerm (weaken t) (push a x) = evalTerm t x := by
  rw [←standard_value,←standard_value]
  exact value_weaken standardStructure t x a

def packBound {n:Nat}(t:Term n)(cb:Term (n+1)):Term n :=
  mul (sh t one) (succ (certUpper t cb))
def yTerm {n:Nat}(t:Term n):Term (n+1) := lowT (weaken t) (.var 0)
def cTerm {n:Nat}(t:Term n):Term (n+1) := hiT (weaken t) (.var 0)
def ySub {n:Nat}(t:Term n):Sub (n+1) (n+1) :=
  Fin.cases (yTerm t) (fun j=>.var j.succ)
def cySub {n:Nat}(t:Term n):Sub (n+2) (n+1) :=
  Fin.cases (cTerm t) (ySub t)
theorem ySub_exact {n:Nat}(t:Term n)(x:Args n)(w:Nat):
  evalSub (ySub t) (push w x)=push (evalTerm (yTerm t) (push w x)) x := by
  funext j; cases j using Fin.cases <;>rfl
theorem cySub_exact {n:Nat}(t:Term n)(x:Args n)(w:Nat):
  evalSub (cySub t) (push w x)=push (evalTerm (cTerm t) (push w x))
    (push (evalTerm (yTerm t) (push w x)) x) := by
  funext j; cases j using Fin.cases
  · rfl
  · exact congrFun (ySub_exact t x w) _
theorem pack_decode {n:Nat}(t:Term n)(x:Args n)(a b:Nat)(ha:a≤evalTerm t x):
  let B:=2^(evalTerm t x).size
  let w:=a+B*b
  evalTerm (yTerm t) (push w x)=a ∧ evalTerm (cTerm t) (push w x)=b := by
  dsimp
  have hlt : a < 2^(evalTerm t x).size := Nat.size_le.mp (Nat.size_le_size ha)
  rw [yTerm,lowT_exact,eval_weaken,cTerm,hiT_exact,eval_weaken]
  change (a+2^(evalTerm t x).size*b)%2^(evalTerm t x).size=a ∧
    (a+2^(evalTerm t x).size*b)/2^(evalTerm t x).size=b
  rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt,Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)),Nat.div_eq_of_lt hlt]
  simp
theorem pack_fits {n:Nat}(t:Term n)(cb:Term (n+1))(x:Args n)(a b:Nat)
    (ha:a≤evalTerm t x)(hb:b≤evalTerm cb (push a x)):
    a + 2^(evalTerm t x).size*b ≤ evalTerm (packBound t cb) x := by
  have hlt : a < 2^(evalTerm t x).size := Nat.size_le.mp (Nat.size_le_size ha)
  have hc := hb.trans (certUpper_dom t cb x a ha)
  change _ ≤ 2^((evalTerm t x).size * Nat.size 1) * (evalTerm (certUpper t cb) x+1)
  rw [Nat.size_one,Nat.mul_one,Nat.mul_add,Nat.mul_one]
  exact Nat.add_le_add hlt.le (Nat.mul_le_mul_left _ hc) |>.trans (Nat.add_comm _ _).le

def packTest {n:Nat}(t:Term n)(cb:Term (n+1))(p:OpenFormula (n+2)):OpenFormula (n+1) :=
  .and (.le (yTerm t) (weaken t))
    (.and (.le (cTerm t) (substTerm (ySub t) cb)) (substOpen (cySub t) p))

theorem packTest_exact {n:Nat}(t:Term n)(cb:Term (n+1))(p:OpenFormula (n+2))(x:Args n)(w:Nat):
  standardEval (push w x) (packTest t cb p) ↔
    let a:=evalTerm (yTerm t) (push w x)
    let b:=evalTerm (cTerm t) (push w x)
    a≤evalTerm t x ∧ b≤evalTerm cb (push a x) ∧ standardEval (push b (push a x)) p := by
  simp only [packTest,standardEval,eval_weaken,eval_subst,ySub_exact,eval_substOpen,cySub_exact]

def packCert {n:Nat}(t:Term n){P:Args (n+1)→Prop}(V:Cert P):
    Cert (fun x=>∃ a≤evalTerm t x,P (push a x)) where
  bound := packBound t V.bound
  test := packTest t V.bound V.test
  exact := by
    intro x
    constructor
    · rintro ⟨a,ha,h⟩
      obtain ⟨b,hb,hv⟩ := (V.exact _).mp h
      let w := a + 2^(evalTerm t x).size*b
      refine ⟨w,pack_fits t V.bound x a b ha hb,?_⟩
      rw [packTest_exact]
      have hd:=pack_decode t x a b ha
      change evalTerm (yTerm t) (push w x)=a ∧ evalTerm (cTerm t) (push w x)=b at hd
      rw [hd.1,hd.2]
      exact ⟨ha,hb,hv⟩
    · rintro ⟨w,hw,h⟩
      rw [packTest_exact] at h
      dsimp only at h
      exact ⟨_,h.1,(V.exact _).mpr ⟨_,h.2.1,h.2.2⟩⟩

theorem packed_projection {n:Nat}(t:Term n){P:Args (n+1)→Prop}(V:Cert P)
    (x:Args n)(w:Nat)(h:standardEval (push w x) (packCert t V).test):
    evalTerm (yTerm t) (push w x)≤evalTerm t x ∧
      P (push (evalTerm (yTerm t) (push w x)) x) := by
  change standardEval (push w x) (packTest t V.bound V.test) at h
  rw [packTest_exact] at h
  exact ⟨h.1,(V.exact _).mpr ⟨_,h.2.1,h.2.2⟩⟩

#print axioms packCert
#print axioms packed_projection

def Cert.congr {n:Nat}{P Q:Args n→Prop}(V:Cert P)(h:∀ x,P x↔Q x):Cert Q :=
  ⟨V.bound,V.test,fun x=>(h x).symm.trans (V.exact x)⟩

def certOpen {n:Nat}(p:OpenFormula n):Cert (fun x=>standardEval x p) where
  bound := z
  test := substOpen (shiftSub n) p
  exact := by
    intro x
    have hs (w:Nat): evalSub (shiftSub n) (push w x)=x := by funext j; rfl
    simp only [eval_substOpen,hs]
    constructor
    · intro h; exact ⟨0,Nat.zero_le _,h⟩
    · rintro ⟨_,_,h⟩; exact h

def certAndOpen {n:Nat}{P:Args n→Prop}(p:OpenFormula n)(V:Cert P):
    Cert (fun x=>standardEval x p ∧ P x) where
  bound := V.bound
  test := .and (substOpen (shiftSub n) p) V.test
  exact := by
    intro x
    have hs (w:Nat):evalSub (shiftSub n) (push w x)=x := by funext j; rfl
    simp only [standardEval,eval_substOpen,hs]
    constructor
    · rintro ⟨hp,hP⟩
      obtain ⟨w,hb,ht⟩:=(V.exact x).mp hP
      exact ⟨w,hb,hp,ht⟩
    · rintro ⟨w,hb,hp,ht⟩
      exact ⟨hp,(V.exact x).mpr ⟨w,hb,ht⟩⟩

def skipSecond {n:Nat}:Sub (n+1) (n+2) :=
  Fin.cases (.var 0) (fun j=>.var j.succ.succ)
def certWeaken {n:Nat}{P:Args n→Prop}(V:Cert P):
    Cert (fun x:Args (n+1)=>P (tail x)) where
  bound := weaken V.bound
  test := substOpen skipSecond V.test
  exact := by
    intro x
    let y := tail x
    have hx:push (x 0) y=x := by funext j; cases j using Fin.cases <;>rfl
    have hs (w:Nat):evalSub skipSecond (push w x)=push w y := by
      funext j; cases j using Fin.cases <;>rfl
    rw [show evalTerm (weaken V.bound) x=evalTerm V.bound y by
      rw [←hx,eval_weaken]]
    simp only [eval_substOpen,hs]
    exact V.exact y

def certAnd {n:Nat}{P Q:Args n→Prop}(V:Cert P)(W:Cert Q):Cert (fun x=>P x ∧ Q x) :=
  let Z := packCert V.bound (certAndOpen V.test (certWeaken W))
  Z.congr (fun x=>by
    constructor
    · rintro ⟨a,ha,hv,hq⟩
      exact ⟨(V.exact x).mpr ⟨a,ha,hv⟩,by simpa [push_tail] using hq⟩
    · rintro ⟨hp,hq⟩
      obtain ⟨a,ha,hv⟩:=(V.exact x).mp hp
      exact ⟨a,ha,hv,by simpa [push_tail] using hq⟩)

theorem formedNP_congr {n:Nat}{P Q:Args n→Prop}(h:∀ x,P x↔Q x):
    FormedNP P→FormedNP Q := fun ⟨V⟩=>⟨V.congr h⟩
theorem formedNP_and {n:Nat}{P Q:Args n→Prop}:
    FormedNP P→FormedNP Q→FormedNP (fun x=>P x∧Q x) :=
  fun ⟨V⟩ ⟨W⟩ => ⟨certAnd V W⟩
theorem formedNP_or (hc:FormedComplement){n:Nat}{P Q:Args n→Prop}
    (hP:FormedNP P)(hQ:FormedNP Q):FormedNP (fun x=>P x∨Q x) := by
  classical
  exact formedNP_congr (fun _=>by tauto) (hc _ (formedNP_and (hc _ hP) (hc _ hQ)))
theorem formedNP_exists {n:Nat}(t:Term n){P:Args (n+1)→Prop}:
    FormedNP P→FormedNP (fun x=>∃a≤evalTerm t x,P (push a x)) :=
  fun ⟨V⟩=>⟨packCert t V⟩

def StdTruth {n:Nat}(p:BForm n)(x:Args n):Prop :=
  Holds standardStructure x (bEmbed p)

theorem fixed_bounded_truth_NP (hc:FormedComplement) :
    ∀ {n:Nat}(p:BForm n), FormedNP (StdTruth p)
  | _, .openF p => formedNP_congr (fun x=>(standard_open p x).symm) ⟨certOpen p⟩
  | _, .not p => hc _ (fixed_bounded_truth_NP hc p)
  | _, .and p q => formedNP_and (fixed_bounded_truth_NP hc p) (fixed_bounded_truth_NP hc q)
  | _, .or p q => formedNP_or hc (fixed_bounded_truth_NP hc p) (fixed_bounded_truth_NP hc q)
  | _, .imp p q => by
    classical
    exact formedNP_congr (fun _=>by simp only [StdTruth,bEmbed,Holds]; tauto)
      (formedNP_or hc (hc _ (fixed_bounded_truth_NP hc p)) (fixed_bounded_truth_NP hc q))
  | _, .someLE t p => formedNP_congr (fun x=>by
      change (∃a≤evalTerm t x,StdTruth p (push a x)) ↔ _
      rw [StdTruth,some_sem,standard_value]
      rfl) (formedNP_exists t (fixed_bounded_truth_NP hc p))
  | _, .allLE t p => by
    classical
    apply formedNP_congr _ (hc _ (formedNP_exists t (hc _ (fixed_bounded_truth_NP hc p))))
    intro x
    rw [StdTruth,all_sem,standard_value]
    constructor
    · intro h a ha
      by_contra hn
      exact h ⟨a,ha,hn⟩
    · rintro h ⟨a,ha,hp⟩
      exact hp (h a ha)

theorem literal_packed_verifier (hc:FormedComplement){n:Nat}(t:Term n)(p:BForm (n+1)):
    ∃ (b:Term n)(v:OpenFormula (n+1))(proj:Term (n+1)),
      (∀ x:Args n, (∃ y≤evalTerm t x,StdTruth p (push y x)) →
        ∃ w≤evalTerm b x,standardEval (push w x) v) ∧
      (∀ (x:Args n)(w:Nat), w≤evalTerm b x→standardEval (push w x) v→
        evalTerm proj (push w x)≤evalTerm t x ∧ StdTruth p (push (evalTerm proj (push w x)) x)) := by
  obtain ⟨V⟩ := fixed_bounded_truth_NP hc p
  exact ⟨(packCert t V).bound,(packCert t V).test,yTerm t,
    fun x h=>(packCert t V).exact x |>.mp h,
    fun x w _ hv=>packed_projection t V x w hv⟩

#print axioms fixed_bounded_truth_NP
#print axioms literal_packed_verifier
end ATG.C2430
