import PaperIIIBitGuardModel

namespace ATGPaperIIIPureBitLength
open ATG.TwoSorted ATG.TwoSorted.FullFormula
open PaperI.NativeFormula ATGPaperIIIBitGuard ATGPaperIIIBitGuardModel
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith

/-- A bounded arithmetic graph, with free number variables exponent,value and no strings. -/
def GraphAt (G : Formula) (i v : E) : P := fun d=>
  subBound (fun j=>if j=0 then i d else v d) id G

def Rel (M : Model) (G : Formula) (s : SEnv M) (i v : M.Num) : Prop :=
  Eval M (pairEnv i v) s G

theorem graphAt_eval (M : Model) (G : Formula) (i v : E) (d : Nat)
    (n : NEnv M) (s : SEnv M) :
    Eval M n s (GraphAt G i v d) ↔ Rel M G s (evalTerm M n s (i d)) (evalTerm M n s (v d)) := by
  rw [GraphAt,eval_subBound]
  unfold Rel
  have he : subNEnv M n s (fun j=>if j=0 then i d else v d)=
      pairEnv (evalTerm M n s (i d)) (evalTerm M n s (v d)) := by
    funext j; by_cases h : j=0 <;> simp [subNEnv,pairEnv,h]
  have hs : subSEnv M s id=s := rfl
  rw [he,hs]

theorem rel_env (M : Model) (G : Formula) (HG : formulaScoped 2 0 G)
    (s t : SEnv M) (i v : M.Num) : Rel M G s i v ↔ Rel M G t i v := by
  unfold Rel
  apply formula_local G HG
  · intro j hj; rfl
  · intro j hj; omega

/-- Local graph laws, not an assumed total exponentiation or table-existence axiom. -/
structure GraphLaws (M : Model) (G : Formula) (s : SEnv M) : Prop where
  zero : Rel M G s M.zero M.one
  pos : ∀ i v, Rel M G s i v→strict M M.zero v
  functional : ∀ i v w,Rel M G s i v→Rel M G s i w→v=w
  forward : ∀ i v, Rel M G s i v→Rel M G s (suc M i) (M.add v v)
  backward : ∀ i v, Rel M G s (suc M i) v→∃ w,M.le w v ∧ Rel M G s i w ∧ v=M.add w w

variable {M : Model} (F : BasicFacts M) (HV : Satisfies M V0.Axiom) (s : SEnv M)
include F HV s

/-- An available final exponent graph value implies availability of all earlier
    values bounded by it. Uses actual comprehension, not unbounded exponentiation. -/
theorem powers_below (G : Formula) (L : GraphLaws M G s) (h v : M.Num)
    (he : Rel M G s h v) (i : M.Num) (hi : M.le i h) :
    ∃ w,M.le w v ∧ Rel M G s i w := by
  classical
  by_cases hn : ∃ w,M.le w v ∧ Rel M G s i w
  · exact hn
  exfalso
  let p := (PaperI.NativeFormula.not (existsN (free 1) fun w=>GraphAt G (free 0) w)) 0
  let n : NEnv M := fun _=>v
  obtain ⟨Z,hZ,hm⟩ := comprehension_of_satisfies M HV p n s (suc M h)
  have hp (j : M.Num) (hj : strict M j (suc M h)) :
      M.bit j Z ↔ ¬∃ w,M.le w v ∧ Rel M G s j w := by
    rw [hm j hj]
    simp only [p,PaperI.NativeFormula.not,existsN,free,Eval,push,evalTerm,n]
    constructor
    · intro H ⟨a,ha,hr⟩
      apply H
      exact ⟨a,ha,(graphAt_eval M G _ _ _ _ _).mpr hr⟩
    · intro H ⟨a,ha,hr⟩
      apply H
      exact ⟨a,ha,(graphAt_eval M G _ _ _ _ _).mp hr⟩
  have hbit := (hp i ((F.B11 _ _).mp hi)).mpr hn
  have hnz : M.length Z≠M.zero := by
    intro hz
    have hh := F.L1 i Z hbit
    rw [hz] at hh
    exact hh.2 (F.B7 _ _ hh.1 (F.B9 _))
  obtain ⟨j,_,hj⟩ := F.B12 (M.length Z) hnz
  have hjh : M.le j h := le_of_suc_le_suc F j h (hj.symm ▸ hZ)
  have hjbit := F.L2 j Z hj
  have hmissing := (hp j ((F.B11 _ _).mp hjh)).mp hjbit
  have hjne : j≠h := fun e=>hmissing ⟨v,le_refl F _,e.symm ▸ he⟩
  have hjnext : M.le (suc M j) h := suc_le_of_strict F _ _ ⟨hjh,hjne⟩
  have hjnext_good : ∃ w,M.le w v ∧ Rel M G s (suc M j) w := by
    by_cases hbad : ∃ w,M.le w v ∧ Rel M G s (suc M j) w
    · exact hbad
    exfalso
    have he' := (hp (suc M j) ((F.B11 _ _).mp hjnext)).mpr hbad
    exact (F.L1 _ _ he').2 hj
  obtain ⟨w,hw,hew⟩ := hjnext_good
  obtain ⟨u,hu,heu,_⟩ := L.backward j w hew
  exact hmissing ⟨u,le_trans F HV s _ _ _ hu hw,heu⟩

/-- Pure bounded numerical bitlength relation: first power beyond y. -/
def pureBL (G : Formula) (y h : E) : P :=
  existsN (width y) fun v=>and (GraphAt G h v) (and (lt y v)
    (or (eq h zero) (existsN h fun k=>existsN y fun u=>
      and (eq (succ k) h) (GraphAt G k u))))

def Bracket (M : Model) (G : Formula) (s : SEnv M) (y h : M.Num) : Prop :=
  ∃ v,M.le v (widthM M y) ∧ Rel M G s h v ∧ strict M y v ∧
    (h=M.zero ∨ ∃ k,M.le k h ∧ ∃ u,M.le u y ∧ suc M k=h ∧ Rel M G s k u)

omit F HV s in
theorem pureBL_eval (M : Model) (G : Formula) (y h : M.Num) (s : SEnv M) :
    Eval M (pairEnv y h) s (pureBL G (free 0) (free 1) 0) ↔ Bracket M G s y h := by
  simp only [pureBL,width,existsN,free,eq,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
    add,zero,one,succ,Eval,evalTerm,push,pairEnv,Nat.one_ne_zero,if_true,if_false,Bracket,widthM,suc]
  constructor
  · rintro ⟨v,hv,hg,hy,h0|⟨k,hk,u,hu,hke,hgk⟩⟩
    · exact ⟨v,hv,(graphAt_eval M G _ _ _ _ _).mp hg,hy,Or.inl h0⟩
    · exact ⟨v,hv,(graphAt_eval M G _ _ _ _ _).mp hg,hy,Or.inr ⟨k,hk,u,hu,hke,(graphAt_eval M G _ _ _ _ _).mp hgk⟩⟩
  · rintro ⟨v,hv,hg,hy,h0|⟨k,hk,u,hu,hke,hgk⟩⟩
    · exact ⟨v,hv,(graphAt_eval M G _ _ _ _ _).mpr hg,hy,Or.inl h0⟩
    · exact ⟨v,hv,(graphAt_eval M G _ _ _ _ _).mpr hg,hy,Or.inr ⟨k,hk,u,hu,hke,(graphAt_eval M G _ _ _ _ _).mpr hgk⟩⟩

def graphBit (G : Formula) (u y h : E) : P :=
  or (eq u (mul (succ h) (succ (width y))))
    (existsN h fun i=>existsN (width y) fun a=>
      and (eq u (blAddr y i a)) (GraphAt G i a))

theorem bracket_build (G : Formula) (L : GraphLaws M G s) (y h : M.Num)
    (H : Bracket M G s y h) : ∃ Z,BLSem M y h Z := by
  obtain ⟨v,hv,hgv,hy,hprev⟩ := H
  let ns := pairEnv y h
  let p := (graphBit G (free 0) (free 1) (free 2)) 0
  obtain ⟨Z,hZ,hbits⟩ := comprehension_of_satisfies M HV p ns s (suc M (areaM M y h))
  have hdef (u : M.Num) (hu : strict M u (suc M (areaM M y h))) :
    M.bit u Z ↔ u=areaM M y h ∨ ∃ i,M.le i h ∧ ∃ a,M.le a (widthM M y) ∧
      u=addrM M y i a ∧ Rel M G s i a := by
    rw [hbits u hu]
    simp only [p,graphBit,width,blAddr,PaperI.NativeFormula.or,existsN,eq,PaperI.NativeFormula.and,add,mul,succ,free,one,
      Eval,evalTerm,push,ns,pairEnv,Nat.one_ne_zero,if_true,if_false,widthM,addrM,areaM,suc]
    constructor
    · rintro (h|⟨i,hi,a,ha,he,hg⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,ha,he,(graphAt_eval M G _ _ _ _ _).mp hg⟩
    · rintro (h|⟨i,hi,a,ha,he,hg⟩)
      · exact Or.inl h
      · exact Or.inr ⟨i,hi,a,ha,he,(graphAt_eval M G _ _ _ _ _).mpr hg⟩
  have hmarker := (hdef _ ((F.B11 _ _).mp (le_refl F _))).mpr (Or.inl rfl)
  have hrow (i : M.Num) (hi : M.le i h) (a : M.Num) (ha : M.le a (widthM M y)) :
      M.bit (addrM M y i a) Z ↔ Rel M G s i a := by
    have hinside := rect_inside_general F HV s i h a (suc M (widthM M y)) hi ((F.B11 _ _).mp ha)
    have hb := hdef _ (strict_le_trans F HV s _ _ _ hinside (le_suc F _ _ (le_refl F _)))
    constructor
    · intro hbit
      rcases hb.mp hbit with hbad|⟨j,hj,z,hz,he,hg⟩
      · exact False.elim (hinside.2 hbad)
      · obtain ⟨hij,haz⟩ := rect_unique_general F HV s i j a z (suc M (widthM M y))
          ((F.B11 _ _).mp ha) ((F.B11 _ _).mp hz) he
        subst j; subst z
        exact hg
    · intro hg
      exact hb.mpr (Or.inr ⟨i,hi,a,ha,rfl,hg⟩)
  have hpre (i : M.Num) (hi : strict M i h) : ∃ a,M.le a y ∧ Rel M G s i a := by
    rcases hprev with h0|⟨k,hk,u,hu,hke,hg⟩
    · subst h
      exact False.elim (hi.2 (F.B7 _ _ hi.1 (F.B9 _)))
    · have hik : M.le i k := (F.B11 _ _).mpr (hke.symm ▸ hi)
      obtain ⟨a,ha,hga⟩ := powers_below F HV s G L k u hg i hik
      exact ⟨a,le_trans F HV s _ _ _ ha hu,hga⟩
  refine ⟨Z,⟨?_,hmarker,?_,?_,?_,?_⟩⟩
  · exact F.B7 _ _ hZ (suc_le_of_strict F _ _ (F.L1 _ _ hmarker))
  · exact (hrow M.zero (F.B9 _) M.one (one_le_width F HV s y)).mpr L.zero
  · intro i hi
    obtain ⟨a,ha,hga⟩ := powers_below F HV s G L h v hgv i hi
    refine ⟨a,le_trans F HV s _ _ _ ha hv,?_⟩
    intro z hz
    exact (hrow i hi z hz).trans ⟨fun hg=>L.functional i z a hg hga,fun e=>e.symm ▸ hga⟩
  · intro i hi a ha b hb hA hB
    have hga := (hrow i hi.1 a ha).mp hA
    have hgb := (hrow (suc M i) (suc_le_of_strict F _ _ hi) b hb).mp hB
    obtain ⟨u,hu,hgu⟩ := hpre i hi
    exact ⟨(L.functional i a u hga hgu).symm ▸ hu,L.functional _ _ _ hgb (L.forward i a hga)⟩
  · intro a ha hA
    have he := L.functional h a v ((hrow h (le_refl F _) a ha).mp hA) hgv
    exact he.symm ▸ hy

theorem cert_graph (G : Formula) (L : GraphLaws M G s) (HG : formulaScoped 2 0 G)
    (y h : M.Num) (Z : M.Str) (H : BLSem M y h Z)
    (i : M.Num) (hi : M.le i h) :
    ∀ a,M.le a (widthM M y) → M.bit (addrM M y i a) Z→Rel M G s i a := by
  let p := (all (width (free 1)) fun a=>imp (bit (blAddr (free 1) (free 0) a) 0) (GraphAt G (free 0) a)) 0
  let ns : NEnv M := fun _=>y
  let ss : SEnv M := fun _=>Z
  have he (j : M.Num) : Eval M (push j ns) ss p ↔
      ∀ a,M.le a (widthM M y)→M.bit (addrM M y j a) Z→Rel M G s j a := by
    simp only [p,all,width,free,imp,bit,blAddr,add,mul,succ,one,Eval,evalTerm,push,ns,ss,widthM,addrM,suc]
    constructor
    · intro hp a ha hA
      exact (rel_env M G HG ss s j a).mp ((graphAt_eval M G _ _ _ _ _).mp (hp a ha hA))
    · intro hp a ha hA
      exact (graphAt_eval M G _ _ _ _ _).mpr ((rel_env M G HG ss s j a).mpr (hp a ha hA))
  apply (he i).mp
  apply bounded_induction F HV p ns ss i
  · apply (he M.zero).mpr
    intro a ha hA
    have h0 := row_zero_one F HV s y h Z H a ha hA
    exact h0.symm ▸ L.zero
  · intro j hj IH
    have hjh := strict_le_trans F HV s _ _ _ hj hi
    obtain ⟨a,ha,ha'⟩ := H.rows j hjh.1
    have hA := (ha' a ha).mpr rfl
    have hGA := (he j).mp IH a ha hA
    apply (he (suc M j)).mpr
    intro b hb hB
    have hstep := (H.step j hjh a ha b hb hA hB).2
    exact hstep.symm ▸ L.forward j a hGA

theorem cert_bracket (G : Formula) (L : GraphLaws M G s) (HG : formulaScoped 2 0 G)
    (y h : M.Num) (Z : M.Str) (H : BLSem M y h Z) : Bracket M G s y h := by
  obtain ⟨v,hv,hb⟩ := H.rows h (le_refl F _)
  have hbit := (hb v hv).mpr rfl
  refine ⟨v,hv,cert_graph F HV s G L HG y h Z H h (le_refl F _) v hv hbit,H.last v hv hbit,?_⟩
  by_cases h0 : h=M.zero
  · exact Or.inl h0
  · obtain ⟨k,hk,hke⟩ := F.B12 h h0
    have hks : strict M k h := ⟨hk,fun e=>neq_suc_self F k (e.trans hke.symm)⟩
    obtain ⟨u,hu,hu'⟩ := H.rows k hk
    have huBit := (hu' u hu).mpr rfl
    have hlast : M.bit (addrM M y (suc M k) v) Z := hke.symm ▸ hbit
    exact Or.inr ⟨k,hk,u,(H.step k hks u hu v hv huBit hlast).1,hke,
      cert_graph F HV s G L HG y h Z H k hk u hu huBit⟩

theorem pureBL_iff_blWitness (G : Formula) (HG : formulaScoped 2 0 G) (L : GraphLaws M G s)
    (y h : M.Num) :
    Eval M (pairEnv y h) s (pureBL G (free 0) (free 1) 0) ↔
    ∃ Z,Eval M (pairEnv y h) (fun _=>Z) blFormula := by
  rw [pureBL_eval]
  constructor
  · intro hh
    obtain ⟨Z,hZ⟩ := bracket_build F HV s G L y h hh
    exact ⟨Z,(bl_semantics M y h Z).mpr hZ⟩
  · rintro ⟨Z,hZ⟩
    exact cert_bracket F HV s G L HG y h Z ((bl_semantics M y h Z).mp hZ)

theorem bracket_total (G : Formula) (L : GraphLaws M G s) (y : M.Num) :
    ∃ h,M.le h (suc M y) ∧ Bracket M G s y h := by
  let p := (existsN (succ (free 0)) fun h=> pureBL G (free 0) h) 0
  let ns : NEnv M := fun _=>M.zero
  have he (x : M.Num) : Eval M (push x ns) s p ↔
      ∃ h,M.le h (suc M x) ∧ Bracket M G s x h := by
    simp only [p,pureBL,width,existsN,free,eq,lt,PaperI.NativeFormula.and,PaperI.NativeFormula.or,
      add,zero,one,succ,Eval,evalTerm,push,ns,Bracket,widthM,suc]
    constructor
    · rintro ⟨h,hh,v,hv,hg,hy,h0|⟨k,hk,u,hu,hke,hgk⟩⟩
      · exact ⟨h,hh,v,hv,(graphAt_eval M G _ _ _ _ _).mp hg,hy,Or.inl h0⟩
      · exact ⟨h,hh,v,hv,(graphAt_eval M G _ _ _ _ _).mp hg,hy,Or.inr ⟨k,hk,u,hu,hke,(graphAt_eval M G _ _ _ _ _).mp hgk⟩⟩
    · rintro ⟨h,hh,v,hv,hg,hy,h0|⟨k,hk,u,hu,hke,hgk⟩⟩
      · exact ⟨h,hh,v,hv,(graphAt_eval M G _ _ _ _ _).mpr hg,hy,Or.inl h0⟩
      · exact ⟨h,hh,v,hv,(graphAt_eval M G _ _ _ _ _).mpr hg,hy,Or.inr ⟨k,hk,u,hu,hke,(graphAt_eval M G _ _ _ _ _).mpr hgk⟩⟩
  apply (he y).mp
  apply induction_at F HV p ns s
  · exact (he M.zero).mpr ⟨M.zero,F.B9 _,M.one,one_le_width F HV s M.zero,L.zero,
      L.pos _ _ L.zero,Or.inl rfl⟩
  · intro x IH
    obtain ⟨h,hh,v,hv,hgv,hx,hprev⟩ := (he x).mp IH
    have hxv : M.le (suc M x) v := suc_le_of_strict F _ _ hx
    apply (he (suc M x)).mpr
    by_cases hvx : v=suc M x
    · refine ⟨suc M h,suc_le_suc F _ _ hh,M.add v v,?_,L.forward _ _ hgv,?_,Or.inr ⟨h,le_suc F _ _ (le_refl F _),v,?_,rfl,hgv⟩⟩
      · rw [hvx]
        exact le_suc F _ _ (le_refl F _)
      · have hp := L.pos h v hgv
        have hpos := add_strict_left F HV s M.zero v v hp
        rw [F.B3] at hpos
        exact hvx ▸ hpos
      · exact hvx ▸ le_refl F _
    · refine ⟨h,le_suc F _ _ hh,v,?_,hgv,⟨hxv,Ne.symm hvx⟩,?_⟩
      · have hxle := le_suc F x x (le_refl F _)
        have ha := add_le_add_right F HV s _ _ x hxle
        have hb := add_le_add_left F HV s _ _ (suc M x) hxle
        exact le_trans F HV s _ _ _ hv (suc_le_suc F _ _ (le_trans F HV s _ _ _ ha hb))
      · rcases hprev with h0|⟨k,hk,u,hu,he,hg⟩
        · exact Or.inl h0
        · exact Or.inr ⟨k,hk,u,le_suc F _ _ hu,he,hg⟩

theorem blWitness_total_from_graph (G : Formula) (L : GraphLaws M G s) (y : M.Num) :
    ∃ h,M.le h (suc M y) ∧ ∃ Z,Eval M (pairEnv y h) (fun _=>Z) blFormula := by
  obtain ⟨h,hh,hb⟩ := bracket_total F HV s G L y
  obtain ⟨Z,hZ⟩ := bracket_build F HV s G L y h hb
  exact ⟨h,hh,Z,(bl_semantics M y h Z).mpr hZ⟩

def pureAt (G : Formula) (y h : Nat) : Formula :=
  subBound (fun i=>.var (if i=0 then y else h)) id (pureBL G (free 0) (free 1) 0)

omit F HV s in
theorem pureAt_eval (M : Model) (G : Formula) (y h : Nat) (n : NEnv M) (s : SEnv M) :
    Eval M n s (pureAt G y h) ↔ Bracket M G s (n y) (n h) := by
  rw [pureAt,eval_subBound]
  have he : subNEnv M n s (fun i=>.var (if i=0 then y else h))=pairEnv (n y) (n h) := by
    funext i; by_cases he : i=0 <;> simp [subNEnv,evalTerm,pairEnv,he]
  rw [he]
  exact pureBL_eval M G _ _ s

def pureGuard (G : Formula) (p d : Nat) : Formula :=
  .and (.le (.var 0) (.var 1))
    (.and (V0.lt .zero (.var 1))
      (.and (.le (powTerm (.var 2) d) (powTerm (.var 3) p))
        (.and (pureAt G 0 2) (pureAt G 1 3))))

omit F HV s in
theorem pureGuard_iff_guardPred (M : Model) (HV : Satisfies M V0.Axiom)
    (G : Formula) (HG : formulaScoped 2 0 G) (n : NEnv M) (s : SEnv M)
    (L : GraphLaws M G s) (p d : Nat) :
    Eval M n s (pureGuard G p d) ↔ guardPred M p d n := by
  let F := basic_facts M HV s
  change (M.le (n 0) (n 1) ∧ strict M M.zero (n 1) ∧
    M.le (evalTerm M n s (powTerm (.var 2) d)) (evalTerm M n s (powTerm (.var 3) p)) ∧
    Eval M n s (pureAt G 0 2) ∧ Eval M n s (pureAt G 1 3)) ↔ _
  have hpow (a : Nat) (e : Nat) (t : SEnv M) :
      evalTerm M n s (powTerm (.var a) e)=evalTerm M n t (powTerm (.var a) e) := by
    rw [powTerm_model,powTerm_model]
    rfl
  constructor
  · rintro ⟨hr,hx,hp,hA,hB⟩
    obtain ⟨A,hA'⟩ := bracket_build F HV s G L (n 0) (n 2) ((pureAt_eval M G 0 2 n s).mp hA)
    obtain ⟨B,hB'⟩ := bracket_build F HV s G L (n 1) (n 3) ((pureAt_eval M G 1 3 n s).mp hB)
    refine ⟨A,B,hr,hx,?_,(blAt_semantics M 0 2 0 n _).mpr hA',(blAt_semantics M 1 3 1 n _).mpr hB'⟩
    change M.le (evalTerm M n (fun i=>if i=0 then A else B) (powTerm (.var 2) d))
      (evalTerm M n (fun i=>if i=0 then A else B) (powTerm (.var 3) p))
    rw [← hpow 2 d,← hpow 3 p]
    exact hp
  · rintro ⟨A,B,hr,hx,hp,hA,hB⟩
    refine ⟨hr,hx,?_,(pureAt_eval M G 0 2 n s).mpr ?_,(pureAt_eval M G 1 3 n s).mpr ?_⟩
    · change M.le (evalTerm M n (fun i=>if i=0 then A else B) (powTerm (.var 2) d))
        (evalTerm M n (fun i=>if i=0 then A else B) (powTerm (.var 3) p)) at hp
      rw [hpow 2 d (fun i=>if i=0 then A else B),hpow 3 p (fun i=>if i=0 then A else B)]
      exact hp
    · exact cert_bracket F HV s G L HG _ _ A ((blAt_semantics M 0 2 0 n _).mp hA)
    · exact cert_bracket F HV s G L HG _ _ B ((blAt_semantics M 1 3 1 n _).mp hB)

def pureH (G : Formula) (m p d : Nat) : FullFormula := .implies (.bounded (pureGuard G p d)) (modal m)

omit F HV s in
theorem pureH_iff_H (M : Model) (HV : Satisfies M V0.Axiom) (G : Formula)
    (HG : formulaScoped 2 0 G) (L : ∀ s : SEnv M,GraphLaws M G s) (m p d : Nat) :
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (pureH G m p d)) ↔
    (∀ n : NEnv M,∀ s : SEnv M,Holds M n s (H m p d)) := by
  constructor
  · intro hh
    apply (H_semantics M m p d).mpr
    intro n hg s
    exact hh n s ((pureGuard_iff_guardPred M HV G HG n s (L s) p d).mpr hg)
  · intro hh n s hg
    exact (H_semantics M m p d).mp hh n
      ((pureGuard_iff_guardPred M HV G HG n s (L s) p d).mp hg) s

end ATGPaperIIIPureBitLength
#print axioms ATGPaperIIIPureBitLength.graphAt_eval
#print axioms ATGPaperIIIPureBitLength.rel_env
#print axioms ATGPaperIIIPureBitLength.powers_below
#print axioms ATGPaperIIIPureBitLength.pureBL_eval
#print axioms ATGPaperIIIPureBitLength.bracket_build
#print axioms ATGPaperIIIPureBitLength.cert_graph
#print axioms ATGPaperIIIPureBitLength.cert_bracket
#print axioms ATGPaperIIIPureBitLength.pureBL_iff_blWitness
#print axioms ATGPaperIIIPureBitLength.bracket_total
#print axioms ATGPaperIIIPureBitLength.blWitness_total_from_graph
#print axioms ATGPaperIIIPureBitLength.pureAt_eval
#print axioms ATGPaperIIIPureBitLength.pureGuard_iff_guardPred
#print axioms ATGPaperIIIPureBitLength.pureH_iff_H
