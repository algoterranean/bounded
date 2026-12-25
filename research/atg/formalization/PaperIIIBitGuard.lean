import PaperIIIV0Mod

namespace ATGPaperIIIBitGuard
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIModEntail ATGPaperIIIV0Mod

def width (y : E) : E := succ (add y y)
def blAddr (y i j : E) : E := add (mul i (succ (width y))) j

/-- A marked one-hot doubling graph, with final power the first one
    strictly exceeding y. All number quantifiers are bounded. -/
def blFormula : Formula :=
  let y := free 0
  let h := free 1
  let B := width y
  let area := mul (succ h) (succ B)
  (and (eq (len 0) (succ area)) (and (bit area 0)
    (and (bit (blAddr y zero one) 0)
      (and
        (all h fun i=>existsN B fun v=>all B fun z=>
          iff (bit (blAddr y i z) 0) (eq z v))
        (and
          (all h fun i=>imp (lt i h)
            (all B fun a=>all B fun b=>
              imp (and (bit (blAddr y i a) 0) (bit (blAddr y (succ i) b) 0))
                (and (le a y) (eq b (add a a)))))
          (all B fun v=>imp (bit (blAddr y h v) 0) (lt y v))))))) 0

def blBound (y : Nat) : Nat := 2*y+1
def blAddrN (y i j : Nat) : Nat := i*(blBound y+1)+j

def BLLocal (y h : Nat) (Z : List Bool) : Prop :=
  let B := blBound y
  let area := (h+1)*(B+1)
  Z.length=area+1 ∧ bitAt Z area ∧ bitAt Z 1 ∧
  (∀ i≤h,∃ v≤B,∀ z≤B,bitAt Z (blAddrN y i z) ↔ z=v) ∧
  (∀ i<h,∀ a≤B,∀ b≤B,bitAt Z (blAddrN y i a)→bitAt Z (blAddrN y (i+1) b)→a≤y ∧ b=2*a) ∧
  (∀ v≤B,bitAt Z (blAddrN y h v)→y<v)

def blNumEnv (y h : Nat) : NEnv listModel := fun i=>if i=0 then y else h

theorem blFormula_eval (y h : Nat) (Z : List Bool) :
    Eval listModel (blNumEnv y h) (fun _=>Z) blFormula ↔ BLLocal y h Z := by
  simp [blFormula,blNumEnv,BLLocal,blAddr,width,blAddrN,blBound,listModel,Eval,evalTerm,push,
    all,existsN,free,len,eq,lt,bit,PaperI.NativeFormula.and,imp,iff,add,mul,one,zero,succ,
    bitAt,Nat.lt_iff_le_and_ne,and_imp,Nat.two_mul]
  intro _ _ _
  constructor
  · rintro ⟨hr,hstep,hlast⟩
    exact ⟨fun i hi=>by obtain ⟨a,ha,H⟩:=hr i hi; exact ⟨a,ha,fun j hj=>⟨(H j hj).1,(H j hj).2⟩⟩,hstep,hlast⟩
  · rintro ⟨hr,hstep,hlast⟩
    exact ⟨fun i hi=>by obtain ⟨a,ha,H⟩:=hr i hi; exact ⟨a,ha,fun j hj=>⟨(H j hj).mp,(H j hj).mpr⟩⟩,hstep,hlast⟩

theorem blLocal_bracket (y h : Nat) (Z : List Bool) (H : BLLocal y h Z) :
    y<2^h ∧ ∀ i<h,2^i≤y := by
  classical
  let v : Fin (h+1)→Nat := fun i=>Classical.choose (H.2.2.2.1 i.val (by omega))
  have hv : ∀ i, v i≤blBound y ∧ ∀ z≤blBound y,bitAt Z (blAddrN y i.val z) ↔ z=v i :=
    fun i=>Classical.choose_spec (H.2.2.2.1 i.val (by omega))
  have h0 : v ⟨0,by omega⟩=1 := by
    have h1 : 1≤blBound y := by unfold blBound; omega
    have he := ((hv ⟨0,by omega⟩).2 1 h1).mp (by simpa [blAddrN] using H.2.2.1)
    exact he.symm
  have hstep : ∀ i : Fin h,v i.succ=2*(v i.castSucc) ∧ v i.castSucc≤y := by
    intro i
    have ha := (hv i.castSucc).1
    have hb := (hv i.succ).1
    have hh := H.2.2.2.2.1 i.val i.isLt _ ha _ hb
      (((hv i.castSucc).2 _ ha).mpr rfl) (((hv i.succ).2 _ hb).mpr rfl)
    exact ⟨hh.2,hh.1⟩
  have hpow : ∀ i : Fin (h+1),v i=2^i.val := by
    intro i
    obtain ⟨i,hi⟩ := i
    induction i with
    | zero => exact h0
    | succ i ih =>
      have hj : i<h := by omega
      have hh := (hstep ⟨i,hj⟩).1
      change v ⟨i+1,hi⟩=2*v ⟨i,by omega⟩ at hh
      rw [hh,ih (by omega),Nat.pow_succ,Nat.mul_comm]
  constructor
  · have ha := (hv ⟨h,by omega⟩).1
    have hh := H.2.2.2.2.2 _ ha (((hv ⟨h,by omega⟩).2 _ ha).mpr rfl)
    rw [hpow] at hh
    exact hh
  · intro i hi
    have hh := (hstep ⟨i,hi⟩).2
    rw [hpow] at hh
    exact hh

def blData (y h : Nat) : List Bool :=
  (List.range ((h+1)*(blBound y+1))).map fun j =>
    decide (j%(blBound y+1)=2^(j/(blBound y+1)))

def blWord (y h : Nat) := PaperI.Native.mark (blData y h)

theorem blWord_bit (y h i z : Nat) (hi : i≤h) (hz : z≤blBound y) :
    bitAt (blWord y h) (blAddrN y i z) ↔ z=2^i := by
  let B := blBound y+1
  have hbound : blAddrN y i z<(h+1)*B := by
    exact rect_bound B i h z hi (by omega)
  have hh : blAddrN y i z/B=i := by
    unfold blAddrN
    change (i*B+z)/B=i
    rw [Nat.mul_comm i B,Nat.mul_add_div (by dsimp [B]; omega),Nat.div_eq_of_lt (by dsimp [B]; omega),Nat.add_zero]
  have hm : blAddrN y i z%B=z := by
    unfold blAddrN
    change (i*B+z)%B=z
    rw [Nat.mul_comm i B,Nat.mul_add_mod,Nat.mod_eq_of_lt (by dsimp [B]; omega)]
  unfold bitAt blWord
  rw [mark_getD_data (by simpa [blData,B] using hbound)]
  have hb' : blAddrN y i z<(h+1)*(blBound y+1) := hbound
  simp only [blData,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hb',
    Option.map_some,Option.getD_some,decide_eq_true_eq]
  change blAddrN y i z%B=2^(blAddrN y i z/B) ↔ _
  rw [hm,hh]

theorem blWord_good (y h : Nat) (hFinal : y<2^h) (hPrev : ∀ i<h,2^i≤y) :
    BLLocal y h (blWord y h) := by
  have htop : 2^h≤blBound y := by
    cases h with
    | zero => unfold blBound; simp
    | succ h =>
      have hh := hPrev h (by omega)
      rw [Nat.pow_succ]
      unfold blBound
      omega
  have hpow : ∀ i≤h,2^i≤blBound y := by
    intro i hi
    by_cases he : i=h
    · subst i; exact htop
    · have hh := hPrev i (by omega)
      unfold blBound
      omega
  refine ⟨by simp [blWord,blData,PaperI.Native.mark],?_,?_,?_,?_,?_⟩
  · have he : (blData y h).length=(h+1)*(blBound y+1) := by simp [blData]
    rw [← he]
    simp [bitAt,blWord,PaperI.Native.mark,List.getD_eq_getElem?_getD]
  · have hh := (blWord_bit y h 0 1 (by omega) (by unfold blBound;omega)).mpr (by decide)
    simpa [blAddrN] using hh
  · intro i hi
    exact ⟨2^i,hpow i hi,fun z hz=>blWord_bit y h i z hi hz⟩
  · intro i hi a ha b hb h1 h2
    have heA := (blWord_bit y h i a (by omega) ha).mp h1
    have heB := (blWord_bit y h (i+1) b (by omega) hb).mp h2
    rw [heA,heB,Nat.pow_succ,Nat.mul_comm]
    exact ⟨hPrev i hi,rfl⟩
  · intro v hv hbit
    rw [(blWord_bit y h _ _ (by omega) hv).mp hbit]
    exact hFinal

theorem blWitness_exact (y h : Nat) :
    (∃ Z,Eval listModel (blNumEnv y h) (fun _=>Z) blFormula) ↔ h=ATGPaperIIITrace.bitlen y := by
  constructor
  · rintro ⟨Z,hZ⟩
    obtain ⟨hf,hprev⟩ := blLocal_bracket y h Z ((blFormula_eval y h Z).mp hZ)
    have hle := ATGPaperIIITrace.bitlen_le_of_lt_pow hf
    by_cases he : h=ATGPaperIIITrace.bitlen y
    · exact he
    · have hh : ATGPaperIIITrace.bitlen y<h := by omega
      have h' := hprev _ hh
      have hge := ATGPaperIIITrace.bitlen_ge_of_pow_le h'
      omega
  · intro he
    subst h
    have hFinal : y<2^(ATGPaperIIITrace.bitlen y) := by
      by_cases hy : y=0
      · simp [hy,ATGPaperIIITrace.bitlen]
      · exact (ATGPaperIIITrace.bitlen_bracket (Nat.pos_of_ne_zero hy)).1
    have hPrev : ∀ i<ATGPaperIIITrace.bitlen y,2^i≤y := by
      intro i hi
      by_cases he : 2^i≤y
      · exact he
      · have hh := ATGPaperIIITrace.bitlen_le_of_lt_pow (show y<2^i by omega)
        omega
    exact ⟨_,(blFormula_eval _ _ _).mpr (blWord_good _ _ hFinal hPrev)⟩

theorem bl_scoped : formulaScoped 2 1 blFormula := by
  simp [blFormula,blAddr,width,formulaScoped,termScoped,
    all,existsN,free,len,eq,le,lt,bit,PaperI.NativeFormula.and,imp,iff,add,mul,zero,one,succ]

def blAt (y h z : Nat) : Formula :=
  subBound (fun i=>.var (if i=0 then y else h)) (fun _=>z) blFormula

theorem blAt_standard (y h z : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    Eval listModel n s (blAt y h z) ↔ BLLocal (n y) (n h) (s z) := by
  rw [blAt,eval_subBound]
  rw [formula_local blFormula bl_scoped (n':=blNumEnv (n y) (n h)) (s':=fun _=>s z)]
  · exact blFormula_eval _ _ _
  · intro i hi; by_cases h : i=0 <;> simp [subNEnv,blNumEnv,h,evalTerm]
  · intro i hi; rfl

def powTerm (a : NTerm) : Nat→NTerm
  | 0=>.one
  | e+1=>.mul (powTerm a e) a

theorem powTerm_eval (a : NTerm) (e : Nat) (n : NEnv listModel) (s : SEnv listModel) :
    (show Nat from evalTerm listModel n s (powTerm a e))=(show Nat from evalTerm listModel n s a)^e := by
  induction e with
  | zero=>rfl
  | succ e ih=>
    change (show Nat from evalTerm listModel n s (powTerm a e)) * (show Nat from evalTerm listModel n s a) = (show Nat from evalTerm listModel n s a)^e * (show Nat from evalTerm listModel n s a)
    rw [ih]

/-- Free numeric slots r,x,h_r,h_x. Two certificate string slots 0,1. -/
def guardMatrix (p d : Nat) : Formula :=
  .and (.le (.var 0) (.var 1))
    (.and (V0.lt .zero (.var 1))
      (.and (.le (powTerm (.var 2) d) (powTerm (.var 3) p))
        (.and (blAt 0 2 0) (blAt 1 3 1))))

def guardPred (M : Model) (p d : Nat) (n : NEnv M) : Prop :=
  ∃ A B : M.Str,Eval M n (fun i=>if i=0 then A else B) (guardMatrix p d)

theorem guard_standard (p d : Nat) (n : Nat→Nat) :
    guardPred listModel p d n ↔
      0<n 1 ∧ ATGPaperIIITrace.Guard p d (n 0) (n 1) ∧
      n 2=ATGPaperIIITrace.bitlen (n 0) ∧ n 3=ATGPaperIIITrace.bitlen (n 1) := by
  unfold guardPred
  constructor
  · rintro ⟨A,B,hG⟩
    let s : SEnv listModel := fun i=>if i=0 then A else B
    change n 0≤n 1 ∧ (0≤n 1 ∧ 0≠n 1) ∧
      (show Nat from evalTerm listModel n s (powTerm (.var 2) d))≤(show Nat from evalTerm listModel n s (powTerm (.var 3) p)) ∧
      Eval listModel n s (blAt 0 2 0) ∧ Eval listModel n s (blAt 1 3 1) at hG
    obtain ⟨hr,hx,hpow,hA,hB⟩ := hG
    rw [powTerm_eval,powTerm_eval] at hpow
    change n 2^d≤n 3^p at hpow
    have HA := (blAt_standard 0 2 0 n s).mp hA
    have HB := (blAt_standard 1 3 1 n s).mp hB
    have heA := (blWitness_exact (n 0) (n 2)).mp ⟨A,(blFormula_eval _ _ _).mpr HA⟩
    have heB := (blWitness_exact (n 1) (n 3)).mp ⟨B,(blFormula_eval _ _ _).mpr HB⟩
    exact ⟨by omega,⟨hr,by rwa [heA,heB] at hpow⟩,heA,heB⟩
  · rintro ⟨hx,⟨hr,hpow⟩,heA,heB⟩
    obtain ⟨A,hA⟩ := (blWitness_exact (n 0) (n 2)).mpr heA
    obtain ⟨B,hB⟩ := (blWitness_exact (n 1) (n 3)).mpr heB
    let s : SEnv listModel := fun i=>if i=0 then A else B
    refine ⟨A,B,?_⟩
    change n 0≤n 1 ∧ (0≤n 1 ∧ 0≠n 1) ∧
      (show Nat from evalTerm listModel n s (powTerm (.var 2) d))≤(show Nat from evalTerm listModel n s (powTerm (.var 3) p)) ∧
      Eval listModel n s (blAt 0 2 0) ∧ Eval listModel n s (blAt 1 3 1)
    refine ⟨hr,⟨by omega,by omega⟩,?_,(blAt_standard 0 2 0 n s).mpr ((blFormula_eval _ _ _).mp hA),
      (blAt_standard 1 3 1 n s).mpr ((blFormula_eval _ _ _).mp hB)⟩
    rw [powTerm_eval,powTerm_eval]
    change n 2^d≤n 3^p
    rwa [heA,heB]

theorem guard_env (M : Model) (p d : Nat) (n : NEnv M) (s t : SEnv M)
    (h : ∀ i<2,s i=t i) :
    Eval M n s (guardMatrix p d) ↔ Eval M n t (guardMatrix p d) := by
  simp only [guardMatrix,Eval,evalTerm,V0.lt,blAt,eval_subBound]
  have h0 : subSEnv M s (fun _=>0)=subSEnv M t (fun _=>0) :=
    funext fun _=>h 0 (by decide)
  have h1 : subSEnv M s (fun _=>1)=subSEnv M t (fun _=>1) :=
    funext fun _=>h 1 (by decide)
  have hpow (a : NTerm) (e : Nat) (ha : ∀ n s t,evalTerm M n s a=evalTerm M n t a) :
      evalTerm M n s (powTerm a e)=evalTerm M n t (powTerm a e) := by
    induction e with
    | zero=>rfl
    | succ e ih=>simp only [powTerm,evalTerm,ih,ha n s t]
  rw [h0,h1]
  have hn0 : subNEnv M n s (fun i=>.var (if i=0 then 0 else 2))=
    subNEnv M n t (fun i=>.var (if i=0 then 0 else 2)) := rfl
  have hn1 : subNEnv M n s (fun i=>.var (if i=0 then 1 else 3))=
    subNEnv M n t (fun i=>.var (if i=0 then 1 else 3)) := rfl
  rw [hn0,hn1,hpow (.var 2) d (by intros; rfl),hpow (.var 3) p (by intros; rfl)]

def H (m p d : Nat) : FullFormula :=
  .implies (.someS (.someS (.bounded (guardMatrix p d)))) (modal m)

theorem H_semantics (M : Model) (m p d : Nat) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H m p d)) ↔
      GuardedMod M (guardPred M p d) m := by
  constructor
  · intro hh n hg s
    obtain ⟨A,B,hAB⟩ := hg
    apply hh n s
    refine ⟨B,A,?_⟩
    apply (guard_env M p d n _ _ ?_).mpr hAB
    intro i hi
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl|rfl <;> rfl
  · intro hh n s hg
    obtain ⟨B,A,hAB⟩ := hg
    apply hh n ?_ s
    refine ⟨A,B,?_⟩
    apply (guard_env M p d n _ _ ?_).mpr hAB
    intro i hi
    have h : i=0 ∨ i=1 := by omega
    rcases h with rfl|rfl <;> rfl

theorem H_product_V0 (M : Model) (m k p d : Nat) (hm : 0<m) (hk : 0<k)
    (HV : Satisfies M V0.Axiom) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H (m*k) p d)) ↔
      (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H m p d)) ∧
      (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H k p d)) := by
  rw [H_semantics,H_semantics,H_semantics]
  exact product_guarded_iff_V0 M (guardPred M p d) m k hm hk HV

theorem H_power_V0 (M : Model) (m e p d : Nat) (hm : 0<m)
    (HV : Satisfies M V0.Axiom) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H (m^(e+1)) p d)) ↔
      (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H m p d)) := by
  rw [H_semantics,H_semantics]
  exact primePower_guarded_iff_V0 M (guardPred M p d) m e hm HV

end ATGPaperIIIBitGuard
#print axioms ATGPaperIIIBitGuard.blFormula_eval
#print axioms ATGPaperIIIBitGuard.blLocal_bracket
#print axioms ATGPaperIIIBitGuard.blWord_bit
#print axioms ATGPaperIIIBitGuard.blWord_good
#print axioms ATGPaperIIIBitGuard.blWitness_exact
#print axioms ATGPaperIIIBitGuard.bl_scoped
#print axioms ATGPaperIIIBitGuard.blAt_standard
#print axioms ATGPaperIIIBitGuard.powTerm_eval
#print axioms ATGPaperIIIBitGuard.guard_standard
#print axioms ATGPaperIIIBitGuard.guard_env
#print axioms ATGPaperIIIBitGuard.H_semantics
#print axioms ATGPaperIIIBitGuard.H_product_V0
#print axioms ATGPaperIIIBitGuard.H_power_V0
