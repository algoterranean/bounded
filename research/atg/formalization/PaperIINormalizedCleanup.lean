import PaperIINormalizedSearch
set_option maxRecDepth 10000
namespace ATG.PaperII.NormalizedCleanup
open PaperI.Native ATG.PaperII.Loader ATG.PaperII.FiniteList ATG.PaperII.NormalizedSearch
open ATG.PaperII.KeyMove ATG.PaperII.Comparator
abbrev Bits := PaperI.Native.Bits

def tm (t j : Nat) := if j=0 then 2 else if j≤t then 1 else 0
def clear (f : Nat→Nat) (i j : Nat) := if j<i then 0 else f j
def upd (f : Nat→Nat) (i v j : Nat) := if j=i then v else f j

def cfg (T s ho h0 h1 ht : Nat) (a : Bits) (f g u : Nat→Nat) : Config :=
  ⟨s,0,[0,ho,h0,h1,ht],[List.replicate (T+1) 0,tab T (symbol a),tab T f,tab T g,tab T u],[]⟩

theorem tm_lt (t j : Nat) : tm t j<3 := by
  unfold tm
  split
  · decide
  · split <;> decide

theorem tm_tab (T t : Nat) (h:t≤T) : tab T (tm t)=timer T t := by
  apply List.ext_getElem?
  intro j
  by_cases hj:j≤T
  · cases j with
    | zero => simp [tab,tm,timer]
    | succ j =>
      by_cases hk:j<t
      · simp [tab,tm,timer,show j+1<T+1 by omega,show j+1≤t by omega]
        rw [List.getElem?_append_left (by simpa using hk : j<(List.replicate t 1).length)]
        simp [hk]
      · have hl:j≥t:=by omega
        have hp:j-t<T-t:=by omega
        simp [tab,tm,timer,show j+1<T+1 by omega,show ¬j+1≤t by omega]
        rw [List.getElem?_append_right (by simpa using hl : (List.replicate t 1).length≤j)]
        simp [hp]
  · have hlen:(timer T t).length=T+1:=by simp [timer]; omega
    simp [tab,show ¬j<T+1 by omega,List.getElem?_eq_none (by omega : (timer T t).length≤j)]

theorem tab_of_list (T : Nat) (l : List Nat) (hl:l.length=T+1) :
    tab T (fun j=>l.getD j 0)=l := by
  apply List.ext_getElem?
  intro j
  by_cases hj:j≤T
  · simp [tab,show j<T+1 by omega, List.getElem?_eq_getElem (by omega:j<l.length)]
  · simp [tab,show ¬j<T+1 by omega,List.getElem?_eq_none (by omega:l.length≤j)]

theorem scan_cfg (T s ho h0 h1 ht : Nat) (a : Bits) (f g u : Nat→Nat)
    (hoT:ho≤T) (h0T:h0≤T) (h1T:h1≤T) (htT:ht≤T) :
    scannedWork .decision (cfg T s ho h0 h1 ht a f g u)=[0,symbol a ho,f h0,g h1,u ht] := by
  have ha:=tab_get T (symbol a) ho hoT
  have hf:=tab_get T f h0 h0T
  have hg:=tab_get T g h1 h1T
  have hu:=tab_get T u ht htT
  simp only [List.getD_eq_getElem?_getD] at ha hf hg hu
  simp [cfg,scannedWork,tapes,List.range_succ,List.replicate_succ,ha,hf,hg,hu]

theorem actual_clean (C : Code) (x F : Bits) (T s ho h0 h1 ht : Nat)
    (a : Bits) (f g u : Nat→Nat)
    (hb:base C x≤s) (hs:s<q C x)
    (hT:ho≤T ∧ h0≤T ∧ h1≤T ∧ ht≤T)
    (hf:f h0<3) (hg:g h1<3) (hu:u ht<3) :
    actualRule .decision (code C x) F (cfg T s ho h0 h1 ht a f g u)=
      cleanRow C x s (symbol a ho) (f h0) (g h1) (u ht) := by
  have ha:=symbol_lt a ho
  have hsc:=scan_cfg T s ho h0 h1 ht a f g u hT.1 hT.2.1 hT.2.2.1 hT.2.2.2
  have hidx:rowIndex .decision (cfg T s ho h0 h1 ht a f g u).state
      (inputSymbol F (cfg T s ho h0 h1 ht a f g u).inputHead)
      (scannedWork .decision (cfg T s ho h0 h1 ht a f g u))=
      s*972+symbol a ho*27+f h0*9+g h1*3+u ht := by
    rw [hsc]
    simp [cfg,rowIndex,scanCode,inputSymbol,decision_scans]
    omega
  have hoff:(s*972+symbol a ho*27+f h0*9+g h1*3+u ht)%243=
      symbol a ho*27+f h0*9+g h1*3+u ht:=by omega
  have hw:∀ v∈scannedWork .decision (cfg T s ho h0 h1 ht a f g u),v<3:=by
    rw [hsc]
    intro v hv
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hv
    rcases hv with rfl|rfl|rfl|rfl|rfl <;> omega
  rw [actual_row C x F _ hs hw,hidx,hoff]
  change row C x s (symbol a ho*27+f h0*9+g h1*3+u ht)=_
  rw [row,if_neg (by unfold base at hb; omega),if_neg (by omega)]
  congr 1 <;> omega

theorem upd_same (f : Nat→Nat) (i : Nat) : upd f i (f i)=f := by
  exact update_same f i

theorem clear_next (f : Nat→Nat) (i : Nat) : upd (clear f i) i 0=clear f (i+1) := by
  funext j
  by_cases h:j=i
  · subst j; simp [upd,clear]
  · by_cases h2:j<i
    · simp [upd,clear,h,h2,show j<i+1 by omega]
    · simp [upd,clear,h,h2,show ¬j<i+1 by omega]

theorem tm_back (t : Nat) (ht:0<t) : upd (tm t) t 0=tm (t-1) := by
  funext j
  by_cases h:j=t
  · subst j; simp [upd,tm,show t≠0 by omega,show ¬t≤t-1 by omega]
  · by_cases hz:j=0
    · simp [upd,tm,hz,show (0:Nat)≠t by omega]
    · by_cases hl:j≤t-1
      · simp [upd,tm,h,hz,hl,show j≤t by omega]
      · simp [upd,tm,h,hz,hl,show ¬j≤t by omega]

theorem tm_clear : upd (tm 0) 0 0=(fun _=>0) := by
  funext j; unfold upd tm; split <;> simp_all

theorem apply_clean (F : Bits) (T s ho h0 h1 ht dest : Nat) (a : Bits) (f g u : Nat→Nat)
    (v0 v1 vt mo m0 m1 mt : Nat) (hT:ho≤T ∧ h0≤T ∧ h1≤T ∧ ht≤T) :
    applyRow .decision F (cfg T s ho h0 h1 ht a f g u)
      ⟨dest,[0,symbol a ho,v0,v1,vt,1,1,mo,m0,m1,mt]⟩=
    cfg T dest (moveHead ho mo) (moveHead h0 m0) (moveHead h1 m1) (moveHead ht mt)
      a (upd f h0 v0) (upd g h1 v1) (upd u ht vt) := by
  simp [applyRow,cfg,tapes,List.range_succ,moveInput,moveHead,appendAction,
    tab_same T (symbol a) ho hT.1,tab_set T f h0 v0 hT.2.1,
    tab_set T g h1 v1 hT.2.2.1,tab_set T u ht vt hT.2.2.2]
  exact ⟨rfl,rfl,rfl⟩

theorem clean_step (C : Code) (x F : Bits) (T s ho h0 h1 ht : Nat)
    (a : Bits) (f g u : Nat→Nat)
    (hb:base C x≤s) (hs:s<q C x)
    (hT:ho≤T ∧ h0≤T ∧ h1≤T ∧ ht≤T)
    (hf:f h0<3) (hg:g h1<3) (hu:u ht<3) :
    step .decision (some (code C x)) F (cfg T s ho h0 h1 ht a f g u)=
      applyRow .decision F (cfg T s ho h0 h1 ht a f g u)
        (cleanRow C x s (symbol a ho) (f h0) (g h1) (u ht)) := by
  change (if s<q C x then applyRow .decision F _ (actualRule .decision (code C x) F _) else cfg T s ho h0 h1 ht a f g u)=_
  rw [if_pos hs,actual_clean C x F T s ho h0 h1 ht a f g u hb hs hT hf hg hu]

def rewindCfg (C : Code) (x : Bits) (T t h0 h1 j : Nat) (a : Bits) (f g : Nat→Nat) : Config :=
  cfg T (base C x+1) (a.length-j) (h0-j) (h1-j) (t-j) a f g (tm t)

def sweepCfg (C : Code) (x : Bits) (T t j : Nat) (a : Bits) (f g : Nat→Nat) : Config :=
  cfg T (base C x+2) 0 j j j a (clear f j) (clear g j) (tm t)

def backCfg (C : Code) (x : Bits) (T t j : Nat) (a : Bits) : Config :=
  cfg T (base C x+4) 0 (t-j) (t-j) (t-j) a (fun _=>0) (fun _=>0) (tm (t-j))

theorem rewind_step (C : Code) (x F : Bits) (T t h0 h1 j : Nat) (a : Bits) (f g : Nat→Nat)
    (hT:t<T) (ha:a.length≤t) (h0t:h0≤t) (h1t:h1≤t) (hj:j<t)
    (hf:∀ k,f k<3) (hg:∀ k,g k<3) :
    step .decision (some (code C x)) F (rewindCfg C x T t h0 h1 j a f g)=
      rewindCfg C x T t h0 h1 (j+1) a f g := by
  unfold rewindCfg
  have hB:a.length-j≤T ∧ h0-j≤T ∧ h1-j≤T ∧ t-j≤T:=by omega
  rw [clean_step C x F T _ _ _ _ _ a f g (tm t) (by omega) (by unfold q; omega) hB (hf _) (hg _) (tm_lt _ _)]
  have ht:tm t (t-j)=1:=by simp [tm,show t-j≠0 by omega]
  rw [ht]
  have hr:cleanRow C x (base C x+1) (symbol a (a.length-j)) (f (h0-j)) (g (h1-j)) 1 =
      ⟨base C x+1,[0,symbol a (a.length-j),f (h0-j),g (h1-j),tm t (t-j),1,1,0,0,0,0]⟩ := by
    simp [cleanRow,ht]
  rw [hr,apply_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB,
    upd_same,upd_same,upd_same]
  simp [cfg,moveHead]
  omega

theorem rewind_done (C : Code) (x F : Bits) (T t h0 h1 : Nat) (a : Bits) (f g : Nat→Nat)
    (_hT:t<T) (ha:a.length≤t) (h0t:h0≤t) (h1t:h1≤t)
    (hf:∀ k,f k<3) (hg:∀ k,g k<3) :
    step .decision (some (code C x)) F (rewindCfg C x T t h0 h1 t a f g)=
      sweepCfg C x T t 0 a f g := by
  have hB:0≤T ∧ 0≤T ∧ 0≤T ∧ 0≤T:=by omega
  have he:rewindCfg C x T t h0 h1 t a f g=cfg T (base C x+1) 0 0 0 0 a f g (tm t):=by
    simp [rewindCfg,Nat.sub_eq_zero_of_le ha,Nat.sub_eq_zero_of_le h0t,Nat.sub_eq_zero_of_le h1t]
  rw [he,clean_step C x F T _ _ _ _ _ a f g (tm t) (by omega) (by unfold q; omega) hB (hf _) (hg _) (tm_lt _ _)]
  have hr:cleanRow C x (base C x+1) (symbol a 0) (f 0) (g 0) (tm t 0)=
      ⟨base C x+2,[0,symbol a 0,f 0,g 0,tm t 0,1,1,1,1,1,1]⟩:=by simp [cleanRow,tm]
  rw [hr,apply_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB,upd_same,upd_same,upd_same]
  have hclear (f : Nat→Nat) : clear f 0=f:=by funext j; simp [clear]
  simp [sweepCfg,moveHead,hclear]

theorem sweep_step (C : Code) (x F : Bits) (T t j : Nat) (a : Bits) (f g : Nat→Nat)
    (hT:t<T) (hj:j≤t) (hf:∀ k,f k<3) (hg:∀ k,g k<3) :
    step .decision (some (code C x)) F (sweepCfg C x T t j a f g)=
      sweepCfg C x T t (j+1) a f g := by
  unfold sweepCfg
  have hB:0≤T ∧ j≤T ∧ j≤T ∧ j≤T:=by omega
  have h0:clear f j j<3:=by simp [clear,hf]
  have h1:clear g j j<3:=by simp [clear,hg]
  rw [clean_step C x F T _ _ _ _ _ a _ _ (tm t) (by omega) (by unfold q; omega) hB h0 h1 (tm_lt _ _)]
  have ht:tm t j≠0:=by unfold tm; split <;> simp
  have hr:cleanRow C x (base C x+2) (symbol a 0) (clear f j j) (clear g j j) (tm t j)=
      ⟨base C x+2,[0,symbol a 0,0,0,tm t j,1,1,1,2,2,2]⟩:=by
    simp [cleanRow,ht]
  rw [hr,apply_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB,clear_next,clear_next,upd_same]
  simp [moveHead]

theorem sweep_done (C : Code) (x F : Bits) (T t : Nat) (a : Bits) (f g : Nat→Nat)
    (hT:t<T) (hf:∀ k,t<k→f k=0) (hg:∀ k,t<k→g k=0) :
    step .decision (some (code C x)) F (sweepCfg C x T t (t+1) a f g)=
      cfg T (base C x+3) 0 (t+1) (t+1) (t+1) a (fun _=>0) (fun _=>0) (tm t) := by
  have h0:clear f (t+1)=(fun _=>0):=by
    funext j; unfold clear; split; rfl; exact hf j (by omega)
  have h1:clear g (t+1)=(fun _=>0):=by
    funext j; unfold clear; split; rfl; exact hg j (by omega)
  unfold sweepCfg
  rw [h0,h1]
  have hB:0≤T∧t+1≤T∧t+1≤T∧t+1≤T:=by omega
  rw [clean_step C x F T _ _ _ _ _ a _ _ (tm t) (by omega) (by unfold q; omega) hB (by decide) (by decide) (tm_lt _ _)]
  have ht:tm t (t+1)=0:=by simp [tm,show ¬t+1≤t by omega]
  have hr:cleanRow C x (base C x+2) (symbol a 0) 0 0 (tm t (t+1))=
      ⟨base C x+3,[0,symbol a 0,0,0,tm t (t+1),1,1,1,1,1,1]⟩:=by simp [cleanRow,ht]
  rw [hr,apply_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [upd_same]
  simp [moveHead]

theorem turn_step (C : Code) (x F : Bits) (T t : Nat) (a : Bits) (hT:t<T) :
    step .decision (some (code C x)) F
      (cfg T (base C x+3) 0 (t+1) (t+1) (t+1) a (fun _=>0) (fun _=>0) (tm t))=
      backCfg C x T t 0 a := by
  have hB:0≤T∧t+1≤T∧t+1≤T∧t+1≤T:=by omega
  rw [clean_step C x F T _ _ _ _ _ a _ _ (tm t) (by omega) (by unfold q; omega) hB (by decide) (by decide) (tm_lt _ _)]
  have ht:tm t (t+1)=0:=by simp [tm,show ¬t+1≤t by omega]
  have hr:cleanRow C x (base C x+3) (symbol a 0) 0 0 (tm t (t+1))=
      ⟨base C x+4,[0,symbol a 0,0,0,tm t (t+1),1,1,1,0,0,0]⟩:=by simp [cleanRow,ht]
  rw [hr,apply_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [upd_same]
  simp [backCfg,moveHead]

theorem back_step (C : Code) (x F : Bits) (T t j : Nat) (a : Bits)
    (hT:t<T) (hj:j<t) :
    step .decision (some (code C x)) F (backCfg C x T t j a)=backCfg C x T t (j+1) a := by
  unfold backCfg
  have hB:0≤T∧t-j≤T∧t-j≤T∧t-j≤T:=by omega
  rw [clean_step C x F T _ _ _ _ _ a _ _ (tm (t-j)) (by omega) (by unfold q; omega) hB (by decide) (by decide) (tm_lt _ _)]
  have ht:tm (t-j) (t-j)=1:=by simp [tm,show t-j≠0 by omega]
  have hr:cleanRow C x (base C x+4) (symbol a 0) 0 0 (tm (t-j) (t-j))=
      ⟨base C x+4,[0,symbol a 0,0,0,0,1,1,1,0,0,0]⟩:=by simp [cleanRow,ht]
  rw [hr,apply_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [upd_same]
  rw [tm_back _ (by omega),show t-j-1=t-(j+1) by omega]
  simp [moveHead,cfg]
  omega

theorem back_done (C : Code) (x F : Bits) (T t : Nat) (a : Bits) :
    step .decision (some (code C x)) F (backCfg C x T t t a)=
      cfg T (q C x) 0 0 0 0 a (fun _=>0) (fun _=>0) (fun _=>0) := by
  simp only [backCfg,Nat.sub_self]
  have hB:0≤T∧0≤T∧0≤T∧0≤T:=by omega
  rw [clean_step C x F T _ _ _ _ _ a _ _ (tm 0) (by omega) (by unfold q; omega) hB (by decide) (by decide) (tm_lt _ _)]
  have hr:cleanRow C x (base C x+4) (symbol a 0) 0 0 (tm 0 0)=
      ⟨q C x,[0,symbol a 0,0,0,0,1,1,1,1,1,1]⟩:=by simp [cleanRow,tm]
  rw [hr,apply_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB]
  simp only [upd_same]
  rw [tm_clear]
  rfl

/-- General finite prefix concatenation using actual native step
equations and live source states, not assumed trajectory chunks. -/
theorem loop_then (A : Code) (F : Bits) (p : Nat→Config) (i n u : Nat) (z : Config)
    (hl:∀ j, i≤j→j<i+n→(p j).state<A.q)
    (hs:∀ j, i≤j→j<i+n→step .decision (some A) F (p j)=p (j+1))
    (hr:Runs A F (p (i+n)) u z) :
    Runs A F (p i) (n+u) z := by
  induction n generalizing i with
  | zero => simpa using hr
  | succ n ih =>
    rw [show n+1+u=(n+u)+1 by omega]
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (p (i+1)) _ _
    · exact hl i (by omega) (by omega)
    · exact hs i (by omega) (by omega)
    · apply ih (i+1) (fun j hj ht=>hl j (by omega) (by omega))
        (fun j hj ht=>hs j (by omega) (by omega))
      rw [show i+1+n=i+(n+1) by omega]
      exact hr

def finalCfg (C : Code) (x : Bits) (T : Nat) (a : Bits) : Config :=
  cfg T (q C x) 0 0 0 0 a (fun _=>0) (fun _=>0) (fun _=>0)

theorem back_runs (C : Code) (x F : Bits) (T t : Nat) (a : Bits) (hT:t<T) :
    Runs (code C x) F (backCfg C x T t 0 a) (t+1) (finalCfg C x T a) := by
  have hend:Runs (code C x) F (backCfg C x T t t a) 1 (finalCfg C x T a) := by
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (finalCfg C x T a) _ 0
    · simp [backCfg,cfg,NormalizedSearch.code,q]
    · exact back_done C x F T t a
    · simp [Runs,endAt,tr,makeChain]
  apply loop_then _ _ (fun j=>backCfg C x T t j a) 0 t 1 _
  · intro j _ _; simp [backCfg,cfg,NormalizedSearch.code,q]
  · intro j _ hj; exact back_step C x F T t j a hT (by omega)
  · simpa using hend

theorem sweep_runs (C : Code) (x F : Bits) (T t : Nat) (a : Bits) (f g : Nat→Nat)
    (hT:t<T) (hf:∀ k,f k<3) (hg:∀ k,g k<3)
    (hfb:∀ k,t<k→f k=0) (hgb:∀ k,t<k→g k=0) :
    Runs (code C x) F (sweepCfg C x T t 0 a f g) (2*t+4) (finalCfg C x T a) := by
  let turn:=cfg T (base C x+3) 0 (t+1) (t+1) (t+1) a (fun _=>0) (fun _=>0) (tm t)
  have hb:=back_runs C x F T t a hT
  have hturn:Runs (code C x) F turn (t+2) (finalCfg C x T a) := by
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (backCfg C x T t 0 a) _ (t+1)
    · simp [turn,cfg,NormalizedSearch.code,q]
    · exact turn_step C x F T t a hT
    · exact hb
  have hsweep:Runs (code C x) F (sweepCfg C x T t (t+1) a f g) (t+3) (finalCfg C x T a):=by
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ turn _ (t+2)
    · simp [sweepCfg,cfg,NormalizedSearch.code,q]
    · exact sweep_done C x F T t a f g hT hfb hgb
    · exact hturn
  rw [show 2*t+4=(t+1)+(t+3) by omega]
  apply loop_then _ _ (fun j=>sweepCfg C x T t j a f g) 0 (t+1) (t+3) _
  · intro j _ _; simp [sweepCfg,cfg,NormalizedSearch.code,q]
  · intro j _ hj; exact sweep_step C x F T t j a f g hT (by omega) hf hg
  · simpa using hsweep

theorem rewind_runs (C : Code) (x F : Bits) (T t h0 h1 : Nat) (a : Bits) (f g : Nat→Nat)
    (hT:t<T) (ha:a.length≤t) (h0t:h0≤t) (h1t:h1≤t)
    (hf:∀ k,f k<3) (hg:∀ k,g k<3)
    (hfb:∀ k,t<k→f k=0) (hgb:∀ k,t<k→g k=0) :
    Runs (code C x) F (rewindCfg C x T t h0 h1 0 a f g) (3*t+5) (finalCfg C x T a) := by
  have hs:=sweep_runs C x F T t a f g hT hf hg hfb hgb
  have hr:Runs (code C x) F (rewindCfg C x T t h0 h1 t a f g) (2*t+5) (finalCfg C x T a):=by
    apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (sweepCfg C x T t 0 a f g) _ (2*t+4)
    · simp [rewindCfg,cfg,NormalizedSearch.code,q]
    · exact rewind_done C x F T t h0 h1 a f g hT ha h0t h1t hf hg
    · exact hs
  rw [show 3*t+5=t+(2*t+5) by omega]
  apply loop_then _ _ (fun j=>rewindCfg C x T t h0 h1 j a f g) 0 t (2*t+5) _
  · intro j _ _; simp [rewindCfg,cfg,NormalizedSearch.code,q]
  · intro j _ hj; exact rewind_step C x F T t h0 h1 j a f g hT ha h0t h1t (by omega) hf hg
  · simpa using hr

theorem cleanup_entry (C : Code) (x F : Bits) (T t h0 h1 : Nat) (a : Bits) (f g : Nat→Nat)
    (hT:t<T) (ha:a.length≤t) (h0t:h0≤t) (h1t:h1≤t)
    (hf:∀ k,f k<3) (hg:∀ k,g k<3) :
    step .decision (some (code C x)) F (cfg T (base C x) a.length h0 h1 (t+1) a f g (tm t))=
      rewindCfg C x T t h0 h1 0 a f g := by
  have hB:a.length≤T∧h0≤T∧h1≤T∧t+1≤T:=by omega
  rw [clean_step C x F T _ _ _ _ _ a f g (tm t) (by omega) (by unfold q; omega) hB (hf _) (hg _) (tm_lt _ _)]
  rw [cleanRow]
  simp only [if_true]
  rw [apply_clean _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hB,upd_same,upd_same,upd_same]
  simp [rewindCfg,moveHead]

theorem cleanup_runs (C : Code) (x F : Bits) (T t h0 h1 : Nat) (a : Bits) (f g : Nat→Nat)
    (hT:t<T) (ha:a.length≤t) (h0t:h0≤t) (h1t:h1≤t)
    (hf:∀ k,f k<3) (hg:∀ k,g k<3)
    (hfb:∀ k,t<k→f k=0) (hgb:∀ k,t<k→g k=0) :
    Runs (code C x) F (cfg T (base C x) a.length h0 h1 (t+1) a f g (tm t))
      (3*t+6) (finalCfg C x T a) := by
  apply ATG.PaperII.LiteralVerifier.prepend _ _ _ (rewindCfg C x T t h0 h1 0 a f g) _ (3*t+5)
  · simp [cfg,NormalizedSearch.code,q]
  · exact cleanup_entry C x F T t h0 h1 a f g hT ha h0t h1t hf hg
  · exact rewind_runs C x F T t h0 h1 a f g hT ha h0t h1t hf hg hfb hgb

open ATG.PaperII.GeneratedList (BlankFrom)
open ATG.PaperII.FairProducer (iterate iterate_chain iterate_inv)

theorem search_blank_step (C : Code) (x : Bits) (T i : Nat) (c : Config)
    (hi:PaperI.Native.Inv .search (some C) x T i c) (hb:BlankFrom c i) :
    BlankFrom (step .search (some C) x c) (i+1) := by
  intro k j hj
  by_cases hs:c.state<C.q
  · rw [step,if_pos hs]
    by_cases hk:k<tapes Kind.search
    · have hh:c.workHeads.getD k 0≤i:=hi.2.2.2.1 _ (getD_mem (by rw [hi.2.2.1]; exact hk))
      have hn:c.workHeads.getD k 0≠j:=by omega
      simp only [applyRow,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range hk,
        Option.map_some,Option.getD_some,List.getElem?_set]
      have hn':c.workHeads[k]?.getD 0≠j:=by simpa only [List.getD_eq_getElem?_getD] using hn
      rw [if_neg hn']
      simpa only [List.getD_eq_getElem?_getD] using hb k j (by omega)
    · simp [applyRow,List.getD_eq_getElem?_getD,hk]
  · rw [terminal_frozen (Nat.le_of_not_gt hs)]
    exact hb k j (by omega)

theorem search_blank (C : Code) (x : Bits) (T t : Nat) (hc:Legal .search C) :
    BlankFrom (iterate (step .search (some C) x) (initial .search (some C) T) t) t := by
  induction t with
  | zero =>
    intro k j _
    change ((initial .search (some C) T).workCells.getD k []).getD j 0 = 0
    by_cases hk:k<tapes Kind.search
    · simp [initial,List.getD_eq_getElem?_getD,hk]
      rw [List.getElem?_replicate]; split <;> rfl
    · simp [initial,List.getD_eq_getElem?_getD,hk]
  | succ t ih =>
    exact search_blank_step C x T t _
      (iterate_inv .search C x T t (serialize_exact _ _ hc)) ih

theorem actual_source_bounds (C : Code) (x : Bits) (T t : Nat) (z : Config)
    (hc:Legal .search C) (hr:sourceRun C x (initial .search (some C) T) t z) :
    PaperI.Native.Inv .search (some C) x T t z ∧ BlankFrom z t := by
  have he:iterate (step .search (some C) x) (initial .search (some C) T) t=z := by
    rw [iterate_chain]
    exact hr.1
  rw [←he]
  exact ⟨iterate_inv .search C x T t (serialize_exact _ _ hc),search_blank C x T t hc⟩

theorem cleanup_from_source (C : Code) (x F : Bits) (T t : Nat) (z : Config)
    (hc:Legal .search C) (hr:sourceRun C x (initial .search (some C) T) t z)
    (hstop:C.q≤z.state) (hT:t<T) :
    Runs (code C x) F (embed C x T t z) (3*t+6) (finalCfg C x T z.output) := by
  obtain ⟨hi,hb⟩:=actual_source_bounds C x T t z hc hr
  obtain ⟨_,_,hh,hheads,hcLen,hvals,hout⟩:=hi
  have h0:0<z.workHeads.length:=by simp [tapes] at hh; omega
  have h1:1<z.workHeads.length:=by simp [tapes] at hh; omega
  have h0c:0<z.workCells.length:=by simp [tapes] at hcLen; omega
  have h1c:1<z.workCells.length:=by simp [tapes] at hcLen; omega
  let f:=fun j=>(z.workCells.getD 0 []).getD j 0
  let g:=fun j=>(z.workCells.getD 1 []).getD j 0
  have hf:∀ j,f j<3:=fun j=>valid_getD (hvals _ (getD_mem h0c)).2 j 0 (by decide)
  have hg:∀ j,g j<3:=fun j=>valid_getD (hvals _ (getD_mem h1c)).2 j 0 (by decide)
  have hfb:∀ j,t<j→f j=0:=fun j hj=>hb 0 j (by omega)
  have hgb:∀ j,t<j→g j=0:=fun j hj=>hb 1 j (by omega)
  have he:embed C x T t z=cfg T (base C x) z.output.length (z.workHeads.getD 0 0)
    (z.workHeads.getD 1 0) (t+1) z.output f g (tm t) := by
    simp only [embed,cfg,liveState,if_neg (Nat.not_lt.mpr hstop)]
    rw [symbol_tab T z.output (by omega),tm_tab T t (by omega)]
    rw [show tab T f=z.workCells.getD 0 [] from tab_of_list T _ (hvals _ (getD_mem h0c)).1,
      show tab T g=z.workCells.getD 1 [] from tab_of_list T _ (hvals _ (getD_mem h1c)).1]
  rw [he]
  exact cleanup_runs C x F T t _ _ z.output f g hT hout (hheads _ (getD_mem h0))
    (hheads _ (getD_mem h1)) hf hg hfb hgb

theorem append_runs (A : Code) (F : Bits) (c mid z : Config) (n u : Nat)
    (h1:Runs A F c n mid) (h2:Runs A F mid u z) : Runs A F c (n+u) z := by
  let p:=fun j=>iterate (step .decision (some A) F) c j
  have he:p n=mid:=by
    dsimp [p]; rw [iterate_chain]; exact h1.1
  have h:=loop_then A F p 0 n u z
    (fun j _ hj=>by
      have hJ:j<n:=by omega
      have hh:=h1.2 j hJ
      unfold p; rw [iterate_chain]
      unfold tr at hh
      rw [makeChain_getD_at _ _ _ _ _ (by omega:j≤n)] at hh
      exact hh)
    (fun j _ _=>rfl)
    (by simp only [Nat.zero_add,he]; exact h2)
  exact h

theorem final_layout (C : Code) (x : Bits) (T : Nat) (a : Bits) :
    finalCfg C x T a=shiftConfig (code C x).q (initialCfg a [] T) := by
  simp [finalCfg,cfg,shiftConfig,initialCfg,KeyMove.cfg,blank_tab,
    symbol_tab T [] (Nat.zero_le _),NormalizedSearch.code,Comparator.tape]

/-- Genuine normalized native generator from ANY terminating two-tape
append-output search routine on literal virtual x. No special scratch
layout/cleanup assumption on the source. The actual complete output is
placed on work tape one; all scratch and timer cells erased; all real
heads at origin. Total native elapsed is exactly 4t+7. -/
theorem normalized_ready (C : Code) (x F : Bits) (T t : Nat) (z : Config)
    (hc:Legal .search C) (hr:sourceRun C x (initial .search (some C) T) t z)
    (hstop:C.q≤z.state) (hT:t<T) :
    ATG.PaperII.GeneratedList.ready (code C x) F T ⟨z.output,[],4*t+7⟩ := by
  have hs:=origin_sim C x F T t z hc (by omega) hr
  have hclean:=cleanup_from_source C x F T t z hc hr hstop hT
  have hjoin:=append_runs _ _ _ _ _ _ _ hs hclean
  have hi:=(actual_source_bounds C x T t z hc hr).1
  refine ⟨by simp,?_,?_⟩
  · have ho:=hi.2.2.2.2.2.2
    simp [K]; omega
  · rw [←final_layout C x T z.output,show 4*t+7=(t+1)+(3*t+6) by omega]
    exact hjoin

#print axioms search_blank_step
#print axioms search_blank
#print axioms actual_source_bounds
#print axioms cleanup_from_source
#print axioms append_runs
#print axioms final_layout
#print axioms normalized_ready

#print axioms loop_then
#print axioms back_runs
#print axioms sweep_runs
#print axioms rewind_runs
#print axioms cleanup_entry
#print axioms cleanup_runs

#print axioms rewind_step
#print axioms rewind_done
#print axioms sweep_step
#print axioms sweep_done
#print axioms turn_step
#print axioms back_step
#print axioms back_done

#print axioms tm_lt
#print axioms tm_tab
#print axioms tab_of_list
#print axioms scan_cfg
#print axioms actual_clean
#print axioms upd_same
#print axioms clear_next
#print axioms tm_back
#print axioms tm_clear
#print axioms apply_clean
#print axioms clean_step

end ATG.PaperII.NormalizedCleanup
