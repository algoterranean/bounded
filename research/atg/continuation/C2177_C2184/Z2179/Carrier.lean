import Generator
namespace Z2179
open ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVOpenInduction
open ATG.BinaryPVFOL ATG.BinaryPVProofWithIND ATG.BinaryPVDefiningAxioms
open ATG.G2036 D2042 D2050 D2058 D2066 D2074 D2082 D2090 D2098 D2106 D2114 D2122 D2130 D2138 D2146 D2154 Z2155Builder Z2163 Z2171
noncomputable section
set_option maxHeartbeats 10000000

def power {n:Nat} (q:Term n):Term n:=smashT q C1
def canon {n:Nat} (q:Term n):Term n:=mspT (power q) C1

theorem powerEven {n:Nat} {Γ:List (Form n)} (q i:Term n)
 (h:Derives Γ (strictF i (lenT q))):
 Derives Γ (.eq (mspT (power q) i) (mulT C2 (mspT (power q) (succT i)))) := by
 have hl:=Derives.impE (weak0 (tailLen q i)) (Derives.andL h)
 have hn:=tail_nonzero q i hl (Derives.andR h)
 have he:=Derives.impE (weak0 (smashTail q i)) (Derives.andL h)
 have hh:=Derives.impE (weak0 (smashHalf (mspT q i))) hn
 have ht:=Derives.impE (weak0 (smashTail q (succT i))) (succ_le_intro i (lenT q) (Derives.andL h) (Derives.andR h))
 exact eq_trans_obj he (eq_trans_obj hh (binary_congr_right .mul C2 _ _ (eq_trans_obj (binary_congr_left .smash _ _ _ (weak0 (tail_half q i))) (eq_symm_object ht))))

def powerEqInv {n:Nat} (q t i:Term n):Form n:=
 .imp (.eq (lenT q) (lenT t)) (.imp (.le i (lenT q)) (.imp (.eq (mspT (power q) i) (mspT (power t) i)) (.eq (power q) (power t))))
def powerEqOpen : OpenFormula 3:=
 .imp (.eq (lenT (.var 1)) (lenT (.var 2))) (.imp (.le (.var 0) (lenT (.var 1))) (.imp (.eq (mspT (power (.var 1)) (.var 0)) (mspT (power (.var 2)) (.var 0))) (.eq (power (.var 1)) (power (.var 2)))))

theorem powerEqBase {n:Nat} (q t:Term n):Derives [] (powerEqInv q t C0) := by
 apply Derives.impI;apply Derives.impI;apply Derives.impI
 have h:Derives [.eq (mspT (power q) C0) (mspT (power t) C0),.le C0 (lenT q),.eq (lenT q) (lenT t)] (.eq (mspT (power q) C0) (mspT (power t) C0)):=Derives.hyp (by simp)
 exact eq_trans_obj (eq_symm_object (weak0 (msp_zero_obj (power q)))) (eq_trans_obj h (weak0 (msp_zero_obj (power t))))

theorem powerEqStep {n:Nat} (q t i:Term n):Derives [] (.imp (powerEqInv q t i) (powerEqInv q t (succT i))) := by
 apply Derives.impI;apply Derives.impI;apply Derives.impI;apply Derives.impI
 let Γ:List (Form n):=[.eq (mspT (power q) (succT i)) (mspT (power t) (succT i)),.le (succT i) (lenT q),.eq (lenT q) (lenT t),powerEqInv q t i]
 have h:Derives Γ (.eq (mspT (power q) (succT i)) (mspT (power t) (succT i))):=Derives.hyp (by simp [Γ])
 have hb:Derives Γ (.le (succT i) (lenT q)):=Derives.hyp (by simp [Γ])
 have hl:Derives Γ (.eq (lenT q) (lenT t)):=Derives.hyp (by simp [Γ])
 have ih:Derives Γ (powerEqInv q t i):=Derives.hyp (by simp [Γ])
 have hq:=Derives.andI (succ_le_lower i _ hb) (succ_le_neq i _ hb)
 have htB:=replace_le_right hl hb
 have ht:=Derives.andI (succ_le_lower i _ htB) (succ_le_neq i _ htB)
 have he:=eq_trans_obj (powerEven q i hq) (eq_trans_obj (binary_congr_right .mul C2 _ _ h) (eq_symm_object (powerEven t i ht)))
 exact Derives.impE (Derives.impE (Derives.impE ih hl) (Derives.andL hq)) he

theorem powerEqClosed:Derives [] (.all (embedOpen powerEqOpen)) := by
 let A:=BaseTerm.var (1:Fin 3)
 let B:=BaseTerm.var (2:Fin 3)
 let I:=BaseTerm.var (0:Fin 3)
 have C:BaseTerm (C1:Term 3):=baseSucc (BaseTerm.zero _)
 have P:BaseTerm (power (.var 1:Term 3)):=baseSmash A C
 have Q:BaseTerm (power (.var 2:Term 3)):=baseSmash B C
 have hb:BaseOpen powerEqOpen:=BaseOpen.imp (BaseOpen.eq (baseLen A) (baseLen B)) (BaseOpen.imp (BaseOpen.le I (baseLen A)) (BaseOpen.imp (BaseOpen.eq (baseMsp P I) (baseMsp Q I)) (BaseOpen.eq P Q)))
 refine Derives.impE (Derives.impE (Derives.ax (Ax.successorInduction powerEqOpen hb)) ?_) ?_
 · simpa only [pindBase,powerEqOpen,powerEqInv,power,embedOpen,instanceOf,subst,subst_binary,subst_const_zero,subst_const_one,subst_lenT,substTerm,plug,mspT,smashT] using powerEqBase (.var 0:Term 2) (.var 1)
 · apply Derives.allI
   simpa only [powerEqOpen,powerEqInv,power,embedOpen,sindStep,subst,subst_binary,subst_const_one,subst_lenT,subst_succT,substTerm,mspT,smashT] using powerEqStep (.var 1:Term 3) (.var 2) (.var 0)

theorem equalPower {n:Nat} (q t:Term n):Derives [] (.imp (.eq (lenT q) (lenT t)) (.eq (power q) (power t))) := by
 have h:=reopen_first _ powerEqClosed
 change Derives [] (powerEqInv (.var 1:Term 3) (.var 2) (.var 0)) at h
 let s:Sub 3 n:=Fin.cases (lenT q) (Fin.cases q (fun _=>t))
 have hi:=Derives.sub s h
 have hi':Derives [] (powerEqInv q t (lenT q)):=by
   simpa only [List.map_nil,powerEqInv,power,subst,subst_binary,subst_const_one,subst_lenT,substTerm,mspT,smashT,s] using hi
 apply Derives.impI
 let H:Form n:=.eq (lenT q) (lenT t)
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have ht:=eq_trans_obj (binary_congr_right .msp (power t) _ _ hh) (weak0 (smash_top_tail t))
 have he:=eq_trans_obj (weak0 (smash_top_tail q)) (eq_symm_object ht)
 exact Derives.impE (Derives.impE (Derives.impE (weak0 hi') hh) (weak0 (refl_source _))) he

theorem equalCanon {n:Nat} (q t:Term n):Derives [] (.imp (.eq (lenT q) (lenT t)) (.eq (canon q) (canon t))) := by
 apply Derives.impI
 exact binary_congr_left .msp _ _ C1 (Derives.impE (weak0 (equalPower q t)) (Derives.hyp (by simp)))

theorem oneNonzero {n:Nat}:Derives [] (.not (.eq (C1:Term n) C0)):=succ_ne_zero_obj C0

theorem lenOne {n:Nat}:Derives [] (.eq (lenT (C1:Term n)) C1) := by
 have hz:Derives [] (.eq C1 (digitT true (C0:Term n))) :=eq_symm_object (unary_congr_obj .succ _ _ (mul_zero_obj C2))
 have hm:=digit_half_at true C1 C0 hz
 exact eq_trans_obj (Derives.impE (len_half_obj C1) oneNonzero)
  (unary_congr_obj .succ _ _ (eq_trans_obj (unary_congr_obj .len _ _ hm) len_zero_obj))

theorem powerNonzero {n:Nat} (q:Term n):Derives [] (.not (.eq (power q) C0)) := by
 have hn:=shifted_nonzero q C1 (Γ:=[]) oneNonzero
 apply Derives.notI
 have he:Derives [.eq (power q) C0] (.eq (power q) C0):=Derives.hyp (by simp)
 exact Derives.notE (weak0 hn) (eq_trans_obj (weak0 (mulOneRight (power q))) he)

theorem powerLen {n:Nat} (q:Term n):Derives [] (.eq (lenT (power q)) (succT (lenT q))) := by
 have h:=Derives.impE (shiftLen q C1) oneNonzero
 have he:=unary_congr_obj .len _ _ (mulOneRight (power q))
 have h2:=eq_trans_obj h (binary_congr_right .add (lenT q) _ _ lenOne)
 have h3:=eq_trans_obj h2 (eq_trans_obj (add_succ_obj (lenT q) C0) (unary_congr_obj .succ _ _ (add_zero_obj (lenT q))))
 exact eq_trans_obj (eq_symm_object he) h3

theorem canonLen {n:Nat} (q:Term n):Derives [] (.eq (lenT (canon q)) (lenT q)) := by
 have h:=Derives.impE (len_half_obj (power q)) (powerNonzero q)
 exact succ_inj_source _ _ (eq_trans_obj (eq_symm_object h) (powerLen q))

theorem canonZero {n:Nat}:Derives [] (.eq (canon (C0:Term n)) C0) := by
 exact len_zero_back _ (eq_trans_obj (canonLen C0) len_zero_obj)

theorem canonNonzero {n:Nat} (q:Term n):Derives [] (.imp (.not (.eq q C0)) (.not (.eq (canon q) C0))) := by
 apply Derives.impI;apply Derives.notI
 let Γ:List (Form n):=[.eq (canon q) C0,.not (.eq q C0)]
 have hh:Derives Γ (.eq (canon q) C0):=Derives.hyp (by simp [Γ])
 have hn:Derives Γ (.not (.eq q C0)):=Derives.hyp (by simp [Γ])
 have hl:=eq_trans_obj (eq_symm_object (weak0 (canonLen q))) (eq_trans_obj (unary_congr_obj .len _ _ hh) (weak0 len_zero_obj))
 exact Derives.notE hn (len_zero_back _ hl)

theorem canonParent {n:Nat} (q:Term n):Derives [] (.imp (.not (.eq q C0)) (.eq (mspT (canon q) C1) (canon (mspT q C1)))) := by
 apply Derives.impI
 let H:Form n:=.not (.eq q C0)
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hl:=Derives.impE (weak0 (len_half_obj q)) hh
 have hn:Derives [H] (.not (.eq C0 (lenT q))) := by
   apply Derives.notI
   have h:Derives [.eq C0 (lenT q),H] (.eq C0 (lenT q)):=Derives.hyp (by simp)
   exact Derives.notE (weak0 (succ_ne_zero_obj (lenT (mspT q C1)))) (eq_symm_object (eq_trans_obj h (wcons _ hl)))
 have h1':Derives [H] (.le C1 (lenT q)):=succ_le_intro C0 (lenT q) (weak0 (zero_le_term _)) hn
 exact binary_congr_left .msp _ _ C1 (Derives.impE (weak0 (smashTail q C1)) h1')

theorem subGateValue {n m:Nat} (s:Sub n m) (pw plan j r:Term n):
 substTerm s (gateValue pw plan j r)=gateValue (substTerm s pw) (substTerm s plan) (substTerm s j) (substTerm s r) := by
 simp only [gateValue,planAt,addT,mulT,bitT,mspT,chooseT,eqT,xorT,negT,subst_slice_at,subst_binary,subst_unary,subst_const_zero,subst_const_one,subst_c2,subst_c3,subst_succT]

theorem gateCongrR {n:Nat} {Γ:List (Form n)} (pw plan j r s:Term n) (h:Derives Γ (.eq r s)):
 Derives Γ (.eq (gateValue pw plan j r) (gateValue pw plan j s)) := by
 let F:Form (n+1):=.eq (weaken (gateValue pw plan j r)) (gateValue (weaken pw) (weaken plan) (weaken j) (.var 0))
 have hf (t:Term n):instanceOf F t=.eq (gateValue pw plan j r) (gateValue pw plan j t) := by
   simp only [F,instanceOf,subst,subst_weaken_term,subGateValue,substTerm,plug];rfl
 rw [←hf s];apply Derives.eqReplace F r s h;rw [hf r];exact Derives.eqRefl _

theorem gateCongrJ {n:Nat} {Γ:List (Form n)} (pw plan j k r:Term n) (h:Derives Γ (.eq j k)):
 Derives Γ (.eq (gateValue pw plan j r) (gateValue pw plan k r)) := by
 let F:Form (n+1):=.eq (weaken (gateValue pw plan j r)) (gateValue (weaken pw) (weaken plan) (.var 0) (weaken r))
 have hf (t:Term n):instanceOf F t=.eq (gateValue pw plan j r) (gateValue pw plan t r) := by
   simp only [F,instanceOf,subst,subst_weaken_term,subGateValue,substTerm,plug];rfl
 rw [←hf k];apply Derives.eqReplace F j k h;rw [hf j];exact Derives.eqRefl _

theorem builderLenCongr {n:Nat} {Γ:List (Form n)} (r s p t nc pw plan:Term n) (hr:Derives Γ (.eq r s))
 (hl:Derives Γ (.eq (lenT p) (lenT t))):
 Derives Γ (.eq (builderStepR r p nc pw plan) (builderStepR s t nc pw plan)) := by
 have hG:=eq_trans_obj (gateCongrR pw plan (lenT p) r s hr) (gateCongrJ pw plan (lenT p) (lenT t) s hl)
 have hP:=Derives.impE (weak0 (equalPower p t)) hl
 have hW:=binary_congr_right .mul (power nc) _ _ hP
 have hM:=eq_trans_obj (binary_congr_left .mul _ _ (weight nc p) hG) (binary_congr_right .mul (gateValue pw plan (lenT t) s) _ _ hW)
 exact eq_trans_obj (binary_congr_left .add _ _ _ hr) (binary_congr_right .add s _ _ hM)

def canonInv {n:Nat} (q nc A pw plan:Term n):Form n:=
 .imp (initialFit nc A) (.eq (extendAt q nc A pw plan) (extendAt (canon q) nc A pw plan))
def canonOpen : OpenFormula 5:=.imp (.eq (mspT (.var 2) (lenT (.var 1))) C0)
 (.eq (extendAt (.var 0) (.var 1) (.var 2) (.var 3) (.var 4)) (extendAt (canon (.var 0)) (.var 1) (.var 2) (.var 3) (.var 4)))

theorem canonInvSub {n m:Nat} (s:Sub n m) (q nc A pw plan:Term n):
 subst s (canonInv q nc A pw plan)=canonInv (substTerm s q) (substTerm s nc) (substTerm s A) (substTerm s pw) (substTerm s plan) := by
 simp only [canonInv,initialFit,canon,power,subst,subExtend,mspT,smashT,subst_binary,subst_const_zero,subst_const_one,subst_lenT]

theorem canonInvBase {n:Nat} (nc A pw plan:Term n):Derives [] (canonInv C0 nc A pw plan) := by
 apply Derives.impI
 exact extendCongr _ _ nc A pw plan (eq_symm_object (weak0 canonZero))

theorem canonInvHalf {n:Nat} (q nc A pw plan:Term n):Derives [] (.imp (canonInv (mspT q C1) nc A pw plan) (canonInv q nc A pw plan)) := by
 apply Derives.impI;apply Derives.impI
 let p:=mspT q C1
 let c:=canon q
 let cp:=mspT c C1
 let H:=initialFit nc A
 let I:=canonInv p nc A pw plan
 let Γ:List (Form n):=[H,I]
 have hi:Derives Γ I:=Derives.hyp (by simp [Γ])
 have hh:Derives Γ H:=Derives.hyp (by simp [Γ])
 apply Derives.orE (weak0 (em_obj (.eq q C0)))
 · have hz:Derives (.eq q C0::Γ) (.eq q C0):=Derives.hyp (by simp)
   have hc:=eq_trans_obj (binary_congr_left .msp _ _ C1 (binary_congr_left .smash _ _ C1 hz)) (weak0 canonZero)
   exact extendCongr _ _ nc A pw plan (eq_trans_obj hz (eq_symm_object hc))
 · let Δ:=.not (.eq q C0)::Γ
   have hn:Derives Δ (.not (.eq q C0)):=Derives.hyp (by simp [Δ])
   have hnc:=Derives.impE (weak0 (canonNonzero q)) hn
   have hp:=Derives.impE (weak0 (canonParent q)) hn
   have he:=Derives.impE (wcons (.not (.eq q C0)) hi) (wcons (.not (.eq q C0)) hh)
   have he':=eq_trans_obj he (extendCongr (canon p) cp nc A pw plan (eq_symm_object hp))
   have hl:=eq_trans_obj (eq_symm_object (weak0 (canonLen p) (Γ:=Δ))) (unary_congr_obj .len _ _ (eq_symm_object hp))
   have hq:=Derives.impE (weak0 (generatorStep q nc A pw plan)) (Derives.andI (wcons _ hh) hn)
   have hc:=Derives.impE (weak0 (generatorStep c nc A pw plan)) (Derives.andI (wcons _ hh) hnc)
   exact eq_trans_obj hq (eq_trans_obj (builderLenCongr _ _ p cp nc pw plan he' hl) (eq_symm_object hc))

theorem canonInvClosed:Derives [] (.all (embedOpen canonOpen)) := by
 have hE:embedOpen canonOpen=canonInv (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4):=rfl
 refine Derives.impE (Derives.impE (Derives.ax (Ax.induction canonOpen)) ?_) ?_
 · unfold pindBase instanceOf;rw [hE,canonInvSub];exact canonInvBase (.var 0:Term 4) (.var 1) (.var 2) (.var 3)
 · apply Derives.allI;unfold pindParent;rw [hE,canonInvSub];simpa only [substTerm,msT_eq] using canonInvHalf (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4)

theorem canonGenerator {n:Nat} (q nc A pw plan:Term n):Derives [] (canonInv q nc A pw plan) := by
 have h:=reopen_first _ canonInvClosed
 change Derives [] (canonInv (.var 0:Term 5) (.var 1) (.var 2) (.var 3) (.var 4)) at h
 have hs:=Derives.sub (args5 q nc A pw plan) h
 rw [List.map_nil,canonInvSub] at hs
 exact hs

theorem equalGenerator {n:Nat} (q t nc A pw plan:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.eq (lenT q) (lenT t))) (.eq (extendAt q nc A pw plan) (extendAt t nc A pw plan))) := by
 apply Derives.impI
 let H:Form n:=.and (initialFit nc A) (.eq (lenT q) (lenT t))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hq:=Derives.impE (weak0 (canonGenerator q nc A pw plan)) (Derives.andL hh)
 have ht:=Derives.impE (weak0 (canonGenerator t nc A pw plan)) (Derives.andL hh)
 have hc:=Derives.impE (weak0 (equalCanon q t)) (Derives.andR hh)
 exact eq_trans_obj hq (eq_trans_obj (extendCongr _ _ nc A pw plan hc) (eq_symm_object ht))

theorem bitCongrState {n:Nat} {Γ:List (Form n)} (x y i:Term n) (h:Derives Γ (.eq x y)):
 Derives Γ (.eq (bitT x i) (bitT y i)) :=
 unary_congr_obj bit0Code _ _ (binary_congr_left .msp _ _ i h)

theorem posMono {n:Nat} {Γ:List (Form n)} (nc b q:Term n) (h:Derives Γ (.le (lenT b) (lenT q))):
 Derives Γ (.le (pos nc b) (pos nc q)) :=
 add_mono _ _ _ _ (weak0 (refl_source _)) h

theorem strictLeTrans {n:Nat} {Γ:List (Form n)} (a b c:Term n) (h:Derives Γ (strictF a b)) (k:Derives Γ (.le b c)):
 Derives Γ (strictF a c) := by
 have h':=le_trans _ _ _ (succ_le_intro a b (Derives.andL h) (Derives.andR h)) k
 exact Derives.andI (succ_le_lower a c h') (succ_le_neq a c h')

def birthInv {n:Nat} (q b nc A pw plan i:Term n):Form n:=
 .imp (initialFit nc A) (.imp (.and (.le (lenT b) (lenT q)) (strictF i (pos nc b)))
 (.eq (bitT (extendAt q nc A pw plan) i) (bitT (extendAt b nc A pw plan) i)))
def birthOpen : OpenFormula 7:=
 .imp (.eq (mspT (.var 3) (lenT (.var 2))) C0)
 (.imp (.and (.le (lenT (.var 1)) (lenT (.var 0))) (.and (.le (.var 6) (pos (.var 2) (.var 1))) (.not (.eq (.var 6) (pos (.var 2) (.var 1))))))
 (.eq (bitT (extendAt (.var 0) (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6))
      (bitT (extendAt (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)) (.var 6))))

theorem birthInvSub {n m:Nat} (s:Sub n m) (q b nc A pw plan i:Term n):
 subst s (birthInv q b nc A pw plan i)=birthInv (substTerm s q) (substTerm s b) (substTerm s nc) (substTerm s A) (substTerm s pw) (substTerm s plan) (substTerm s i) := by
 simp only [birthInv,initialFit,strictF,pos,bitT,subst,subExtend,mspT,addT,subst_binary,subst_unary,subst_const_zero,subst_lenT]

theorem birthBase {n:Nat} (b nc A pw plan i:Term n):Derives [] (birthInv C0 b nc A pw plan i) := by
 apply Derives.impI;apply Derives.impI
 let H:=initialFit nc A
 let K:Form n:=.and (.le (lenT b) (lenT C0)) (strictF i (pos nc b))
 have hh:Derives [K,H] H:=Derives.hyp (by simp)
 have hk:Derives [K,H] K:=Derives.hyp (by simp)
 have hz:=Derives.impE (weak0 (zeroLe_source (lenT b))) (replace_le_right (weak0 len_zero_obj) (Derives.andL hk))
 have he:=eq_trans_obj (weak0 len_zero_obj) (eq_symm_object hz)
 exact bitCongrState _ _ i (Derives.impE (weak0 (equalGenerator C0 b nc A pw plan)) (Derives.andI hh he))

theorem birthHalf {n:Nat} (q b nc A pw plan i:Term n):
 Derives [] (.imp (birthInv (mspT q C1) b nc A pw plan i) (birthInv q b nc A pw plan i)) := by
 apply Derives.impI;apply Derives.impI;apply Derives.impI
 let p:=mspT q C1
 let H:=initialFit nc A
 let I:=birthInv p b nc A pw plan i
 let K:Form n:=.and (.le (lenT b) (lenT q)) (strictF i (pos nc b))
 let Γ:List (Form n):=[K,H,I]
 have hh:Derives Γ H:=Derives.hyp (by simp [Γ])
 have hk:Derives Γ K:=Derives.hyp (by simp [Γ])
 have ih:Derives Γ I:=Derives.hyp (by simp [Γ])
 apply Derives.orE (weak0 (em_obj (.eq q C0)))
 · have hz:Derives (.eq q C0::Γ) (.eq q C0):=Derives.hyp (by simp)
   have hl:=eq_trans_obj (unary_congr_obj .len _ _ hz) (weak0 len_zero_obj)
   have hb:=Derives.impE (weak0 (zeroLe_source (lenT b))) (replace_le_right hl (wcons _ (Derives.andL hk)))
   exact bitCongrState _ _ i (Derives.impE (weak0 (equalGenerator q b nc A pw plan)) (Derives.andI (wcons _ hh) (eq_trans_obj hl (eq_symm_object hb))))
 · let Δ:=.not (.eq q C0)::Γ
   have hn:Derives Δ (.not (.eq q C0)):=Derives.hyp (by simp [Δ])
   have hl:=Derives.impE (weak0 (len_half_obj q)) hn
   have hs:=Derives.impE (weak0 (discrete_source (lenT b) (lenT p))) (replace_le_right hl (wcons _ (Derives.andL hk)))
   apply Derives.orE hs
   · let Ω:=.le (lenT b) (lenT p)::Δ
     have hb:Derives Ω (.le (lenT b) (lenT p)):=Derives.hyp (by simp [Ω])
     have hp:=strictLeTrans i (pos nc b) (pos nc p) (wcons _ (wcons _ (Derives.andR hk))) (posMono nc b p hb)
     have hi:=Derives.impE (Derives.impE (wcons _ (wcons _ ih)) (wcons _ (wcons _ hh))) (Derives.andI hb (wcons _ (wcons _ (Derives.andR hk))))
     have hstep:=Derives.impE (weak0 (generatorOld q nc A pw plan i)) (Derives.andI (wcons _ (wcons _ hh)) (Derives.andI (wcons _ hn) hp))
     exact eq_trans_obj hstep hi
   · let Ω:=.eq (lenT b) (succT (lenT p))::Δ
     have hb:Derives Ω (.eq (lenT b) (succT (lenT p))):=Derives.hyp (by simp [Ω])
     have he:=eq_trans_obj (wcons _ hl) (eq_symm_object hb)
     exact bitCongrState _ _ i (Derives.impE (weak0 (equalGenerator q b nc A pw plan)) (Derives.andI (wcons _ (wcons _ hh)) he))

theorem birthClosed:Derives [] (.all (embedOpen birthOpen)) := by
 have hE:embedOpen birthOpen=birthInv (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6):=rfl
 refine Derives.impE (Derives.impE (Derives.ax (Ax.induction birthOpen)) ?_) ?_
 · unfold pindBase instanceOf;rw [hE,birthInvSub];exact birthBase (.var 0:Term 6) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5)
 · apply Derives.allI;unfold pindParent;rw [hE,birthInvSub];simpa only [substTerm,msT_eq] using birthHalf (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)

theorem birthPersist {n:Nat} (q b nc A pw plan i:Term n):Derives [] (birthInv q b nc A pw plan i) := by
 have h:=reopen_first _ birthClosed
 change Derives [] (birthInv (.var 0:Term 7) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6)) at h
 have hs:=Derives.sub (Fin.cases q (Fin.cases b (Fin.cases nc (Fin.cases A (Fin.cases pw (Fin.cases plan (fun _=>i))))))) h
 rw [List.map_nil,birthInvSub] at hs
 exact hs

theorem oldInputPersist {n:Nat} (q nc A pw plan i:Term n):
 Derives [] (.imp (.and (initialFit nc A) (strictF i (lenT nc)))
 (.eq (bitT (extendAt q nc A pw plan) i) (bitT A i))) := by
 apply Derives.impI
 let H:Form n:=.and (initialFit nc A) (strictF i (lenT nc))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have h0:=Derives.impE (weak0 (birthPersist q C0 nc A pw plan i)) (Derives.andL hh)
 have hle:Derives [H] (.le (lenT C0) (lenT q)):=replace_le_left (eq_symm_object (weak0 len_zero_obj)) (weak0 (zero_le_term (lenT q)))
 have hi:=strict_transport i (lenT nc) i (pos nc C0) (Derives.eqRefl _) (eq_symm_object (weak0 (initialPos nc))) (Derives.andR hh)
 have hB:=Derives.impE h0 (Derives.andI hle hi)
 have hb:=Derives.impE (weak0 (fitBaseEq nc A pw plan)) (Derives.andL hh)
 exact eq_trans_obj hB (bitCongrState _ _ i hb)

theorem archiveEqualGenerator (q t nc A pw plan:Term 6):Archived.PrintedProvable
 (Archived.closeAll (.imp (.and (initialFit nc A) (.eq (lenT q) (lenT t))) (.eq (extendAt q nc A pw plan) (extendAt t nc A pw plan)))) :=
 exact_archived_transfer _ (equalGenerator q t nc A pw plan)

theorem archiveBirthPersist (q b nc A pw plan i:Term 7):Archived.PrintedProvable (Archived.closeAll (birthInv q b nc A pw plan i)) :=
 exact_archived_transfer _ (birthPersist q b nc A pw plan i)

theorem gateCongrBits {n:Nat} {Γ:List (Form n)} (pw plan j r s:Term n)
 (hx:Derives Γ (.eq (bitT r (planAt pw plan j C1)) (bitT s (planAt pw plan j C1))))
 (hy:Derives Γ (.eq (bitT r (planAt pw plan j C2)) (bitT s (planAt pw plan j C2)))):
 Derives Γ (.eq (gateValue pw plan j r) (gateValue pw plan j s)) := by
 unfold gateValue
 have hm:=eq_trans_obj (binary_congr_left .mul _ _ _ hx) (binary_congr_right .mul _ _ _ hy)
 have ha:=eq_trans_obj (binary_congr_left .add _ _ _ hx) (binary_congr_right .add _ _ _ hy)
 have hx2:=unary_congr_obj bit0Code _ _ ha
 have hn:=choose_congr (eqT (planAt pw plan j C0) C3) _ C0 (eqT (planAt pw plan j C0) C3) _ C0 (Derives.eqRefl _) hx2 (Derives.eqRefl _)
 have hn2:=choose_congr (eqT (planAt pw plan j C0) C2) _ _ (eqT (planAt pw plan j C0) C2) _ _ (Derives.eqRefl _) hm hn
 exact choose_congr _ _ _ _ _ _ (Derives.eqRefl _) (Derives.eqRefl _) hn2

def bornGatePrem {n:Nat} (q b nc A pw plan:Term n):Form n:=
 let p:=mspT b C1
 let j:=lenT p
 .and (initialFit nc A) (.and (.not (.eq b C0))
 (.and (.le (lenT b) (lenT q))
 (.and (strictF (planAt pw plan j C1) (pos nc p))
       (strictF (planAt pw plan j C2) (pos nc p)))))
def bornGateEq {n:Nat} (q b nc A pw plan:Term n):Form n:=
 let p:=mspT b C1
 .eq (bitT (extendAt q nc A pw plan) (pos nc p)) (gateValue pw plan (lenT p) (extendAt q nc A pw plan))

theorem bornGate {n:Nat} (q b nc A pw plan:Term n):Derives [] (.imp (bornGatePrem q b nc A pw plan) (bornGateEq q b nc A pw plan)) := by
 apply Derives.impI
 let p:=mspT b C1
 let j:=lenT p
 let x:=planAt pw plan j C1
 let y:=planAt pw plan j C2
 let z:=pos nc p
 let H:=bornGatePrem q b nc A pw plan
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hf:=Derives.andL hh
 have hn:=Derives.andL (Derives.andR hh)
 have hl:=Derives.andL (Derives.andR (Derives.andR hh))
 have hxy:=Derives.andR (Derives.andR (Derives.andR hh))
 have hpos:=Derives.impE (weak0 (nextPos nc p b)) (Derives.andI hn (Derives.eqRefl _))
 have hnew:=Derives.impE (weak0 (generatorNew b nc A pw plan)) (Derives.andI hf hn)
 have hz:=strict_transport z (succT z) z (pos nc b) (Derives.eqRefl _) (eq_symm_object hpos) (strict_self_succ z)
 have hzb:=Derives.impE (Derives.impE (weak0 (birthPersist q b nc A pw plan z)) hf) (Derives.andI hl hz)
 have hlen:=Derives.impE (weak0 (len_half_obj b)) hn
 have hprev:=le_trans j (lenT b) (lenT q) (replace_le_right (eq_symm_object hlen) (Derives.andL (strict_self_succ j))) hl
 have hxb:=Derives.impE (Derives.impE (weak0 (birthPersist q p nc A pw plan x)) hf) (Derives.andI hprev (Derives.andL hxy))
 have hyb:=Derives.impE (Derives.impE (weak0 (birthPersist q p nc A pw plan y)) hf) (Derives.andI hprev (Derives.andR hxy))
 have hg:=gateCongrBits pw plan j (extendAt q nc A pw plan) (extendAt p nc A pw plan) hxb hyb
 exact eq_trans_obj hzb (eq_trans_obj hnew (eq_symm_object hg))

theorem archiveBornGate (q b nc A pw plan:Term 6):Archived.PrintedProvable (Archived.closeAll (.imp (bornGatePrem q b nc A pw plan) (bornGateEq q b nc A pw plan))) :=
 exact_archived_transfer _ (bornGate q b nc A pw plan)

theorem directRaw {n:Nat} (q nc A pw plan mask old:Term n):
 Derives [] (.imp (.and (initialFit nc A) (.and (.eq mask old) (.and (sat1F old A)
  (strictF (mspT (witScanT old old A) C1) (lenT nc)))))
  (sat1F mask (extendAt q nc A pw plan))) := by
 apply Derives.impI
 let i:=mspT (witScanT old old A) C1
 let H:Form n:=.and (initialFit nc A) (.and (.eq mask old) (.and (sat1F old A) (strictF i (lenT nc))))
 have hh:Derives [H] H:=Derives.hyp (by simp)
 have hbit:=Derives.impE (weak0 (oldInputPersist q nc A pw plan i)) (Derives.andI (Derives.andL hh) (Derives.andR (Derives.andR (Derives.andR hh))))
 exact Derives.impE (weak0 (Z2147.rawPrem_source mask old A (extendAt q nc A pw plan)))
  (Derives.andI (Derives.andL (Derives.andR hh)) (Derives.andI (Derives.andL (Derives.andR (Derives.andR hh))) (eq_symm_object hbit)))

theorem archiveDirectRaw (q nc A pw plan mask old:Term 7):Archived.PrintedProvable
 (Archived.closeAll (.imp (.and (initialFit nc A) (.and (.eq mask old) (.and (sat1F old A)
  (strictF (mspT (witScanT old old A) C1) (lenT nc)))))
  (sat1F mask (extendAt q nc A pw plan)))) :=
 exact_archived_transfer _ (directRaw q nc A pw plan mask old)

#print axioms powerEven
#print axioms powerEqBase
#print axioms powerEqStep
#print axioms powerEqClosed
#print axioms equalPower
#print axioms equalCanon
#print axioms oneNonzero
#print axioms lenOne
#print axioms powerNonzero
#print axioms powerLen
#print axioms canonLen
#print axioms canonZero
#print axioms canonNonzero
#print axioms canonParent
#print axioms subGateValue
#print axioms gateCongrR
#print axioms gateCongrJ
#print axioms builderLenCongr
#print axioms canonInvSub
#print axioms canonInvBase
#print axioms canonInvHalf
#print axioms canonInvClosed
#print axioms canonGenerator
#print axioms equalGenerator
#print axioms bitCongrState
#print axioms posMono
#print axioms strictLeTrans
#print axioms birthInvSub
#print axioms birthBase
#print axioms birthHalf
#print axioms birthClosed
#print axioms birthPersist
#print axioms oldInputPersist
#print axioms archiveEqualGenerator
#print axioms archiveBirthPersist
#print axioms gateCongrBits
#print axioms bornGate
#print axioms archiveBornGate
#print axioms directRaw
#print axioms archiveDirectRaw
end
end Z2179
