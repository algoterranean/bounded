import PaperIPrefixTokens
import PaperIPrefixBudget
/-! Population of all physical rows of the actual native prefix CNF in arbitrary V0 models. -/
set_option linter.unusedSimpArgs false
set_option linter.unusedSectionVars false
namespace PaperI.PrefixPopulate
open ATG.TwoSorted PaperI.NativeFormula PaperI.PrefixCNF PaperI.PrefixRecord PaperI.PrefixAcquire PaperI.PrefixAssemble PaperI.PrefixInternal PaperI.PrefixAssignment PaperI.PrefixTokens
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open scoped Classical

section Population
variable {M : Model} (F : BasicFacts M) (H : FullFormula.Satisfies M V0.Axiom) (s : SEnv M)
include F H s

theorem recField_exactI (L : M.Num) (r : MRec M) (u a b v : M.Num) (i : Nat) (hi : i<8)
    (ha : RecordArithmeticI M L r.hn r.x r.step r.count u a b) :
    MRecField M L (nv M i) v r ↔ v=fieldPick i r.hn r.hp r.x r.step r.count r.pol a b := by
  unfold MRecField MFieldRaw
  constructor
  · rintro ⟨u',a',b',hh,hf⟩
    obtain ⟨_,rfl,rfl⟩:=recordArithmetic_unique F H s L r.hn r.x r.step r.count u a b u' a' b' ha hh
    exact (fields_pickI F H s i hi _ _ _ _ _ _ _ _ _).mp hf
  · intro hv
    exact ⟨u,a,b,ha,(fields_pickI F H s i hi _ _ _ _ _ _ _ _ _).mpr hv⟩

theorem nodeRecord_existsI (W B D L y j : M.Num) (d : Nat) (e : Tree M) (hw : MWell W B d e) :
    ∃ r : MRec M,
      (r=idleI M∨∃ k x c t,M.le k (nv M 5)∧M.le x D∧M.le c D∧M.le t D∧
       mspec d (mparam M W B W y k x c t) e∧r=gateRecordI M y k x c t j)∧
      ∀ f v,NodeFieldI M W B D L y j f v d e↔MRecField M L f v r := by
  by_cases he : GateExistsI M W B D y d e
  · obtain ⟨k,hk,x,hx,c,hc,t,ht,hs⟩:=he
    refine ⟨gateRecordI M y k x c t j,Or.inr ⟨k,x,c,t,hk,hx,hc,ht,hs,rfl⟩,?_⟩
    intro f v
    constructor
    · rintro (⟨k',hk',x',hx',c',hc',t',ht',hs',hv⟩|⟨hn,hv⟩)
      · obtain ⟨ha,hb,hc,hd⟩:=mspec_unique F H s W B W y k x c t k' x' c' t' d e hw hs hs'
        subst k';subst x';subst c';subst t'
        exact hv
      · exact False.elim (hn ⟨k,hk,x,hx,c,hc,t,ht,hs⟩)
    · intro hv
      exact Or.inl ⟨k,hk,x,hx,c,hc,t,ht,hs,hv⟩
  · refine ⟨idleI M,Or.inl rfl,?_⟩
    intro f v
    constructor
    · rintro (⟨k,hk,x,hx,c,hc,t,ht,hs,hv⟩|⟨hn,hv⟩)
      · exact False.elim (he ⟨k,hk,x,hx,c,hc,t,ht,hs⟩)
      · exact hv
    · intro hv;exact Or.inr ⟨he,hv⟩

theorem row_index_realI (B off j : M.Num) (d : Nat)
    (ho : strict M off (mspan M B d)) (hj : M.le j (suc M B)) :
    strict M (M.add (M.mul off (M.add B (nv M 2))) j) (realRowsI M B d) := by
  have he : M.add B (nv M 2)=suc M (suc M B) := by
    rw [suc,suc,add_assoc F H s,←nv_one F H s,nv_add F]
  have h1:=rect_inside_general F H s off off j (M.add B (nv M 2)) (le_refl F _) (by rw [he];exact (F.B11 _ _).mp hj)
  exact strict_le_trans F H s _ _ _ h1 (mul_mono F H s _ _ _ (suc_le_of_strict F _ _ ho))

theorem row_indicesI (B row : M.Num) (d : Nat) (hr : strict M row (rowsI M B d)) :
    (∃ off,strict M off (mspan M B d)∧∃ j,M.le j (suc M B)∧row=M.add (M.mul off (M.add B (nv M 2))) j)∨
    row=realRowsI M B d∨row=suc M (realRowsI M B d) := by
  by_cases h : strict M row (realRowsI M B d)
  · let K:=M.add B (nv M 2)
    have hp : strict M M.zero K := by
      apply le_strict_trans F H s _ _ _ (F.B9 B)
      unfold K
      have hh:=add_strict_left F H s M.zero (nv M 2) B (nv_strict F 0 2 (by decide))
      simpa [F.B3] using hh
    obtain ⟨q,_,j,_,he,hj⟩:=ATGPaperIIICNBare.divmod_total F H s row K hp
    rw [mul_comm F H s K q] at he
    have hq : strict M q (mspan M B d) := by
      by_cases hq : strict M q (mspan M B d)
      · exact hq
      · have hge : M.le (mspan M B d) q := by
          by_cases heq : q=mspan M B d
          · rw [heq];exact le_refl F _
          · exact (strict_other F q _ hq heq).1
        have hh:=le_trans F H s _ _ _ (mul_mono F H s _ _ K hge) (F.B8 (M.mul q K) j)
        rw [←he] at hh
        exact False.elim (h.2 (F.B7 _ _ h.1 hh))
    have hK : K=suc M (suc M B) := by
      unfold K;rw [suc,suc,add_assoc F H s,←nv_one F H s,nv_add F]
    rw [hK] at hj
    exact Or.inl ⟨q,hq,j,(F.B11 _ _).mpr hj,he⟩
  · by_cases heq : row=realRowsI M B d
    · exact Or.inr (Or.inl heq)
    · have hgt:=strict_other F row _ h heq
      have hlo:=suc_le_of_strict F _ _ hgt
      have hR : rowsI M B d=suc M (suc M (realRowsI M B d)) := by
        unfold rowsI;rw [suc,suc,add_assoc F H s,←nv_one F H s,nv_add F]
      rw [hR] at hr
      exact Or.inr (Or.inr (F.B7 _ _ ((F.B11 _ _).mpr hr) hlo))

def RowChoiceI (M : Model) (W B D row : M.Num) (d : Nat) (e : Tree M) (r : MRec M) : Prop :=
  r=idleI M∨(∃ off j,strict M off (mspan M B d)∧M.le j (suc M B)∧
    row=M.add (M.mul off (M.add B (nv M 2))) j∧∃ k x c t,M.le k (nv M 5)∧M.le x D∧M.le c D∧M.le t D∧
      mspec d (mparam M W B W (M.add W off) k x c t) e∧r=gateRecordI M (M.add W off) k x c t j)∨
  (row=realRowsI M B d∧r=unitI M (M.add W (nv M 2)) M.one)∨
  (row=suc M (realRowsI M B d)∧r=pairI M (suc M (M.add W (mspan M B d))) M.one (suc M (M.add W (mspan M B d))) M.zero)

theorem rowRecord_existsI (W B D L row : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e) (hr : strict M row (rowsI M B d)) :
    ∃ r : MRec M,RowChoiceI M W B D row d e r∧∀ f v,
      RowFieldI M W B D L row f v d e↔MRecField M L f v r := by
  rcases row_indicesI F H s B row d hr with h|he|he
  · obtain ⟨off,ho,j,hj,he⟩:=h
    obtain ⟨r,hr,hr'⟩:=nodeRecord_existsI F H s W B D L (M.add W off) j d e hw
    have hrow:=row_index_realI F H s B off j d ho hj
    rw [←he] at hrow
    refine ⟨r,?_,?_⟩
    · rcases hr with h|h
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨off,j,ho,hj,he,h⟩)
    · intro f v
      constructor
      · rintro (⟨i,hi,k,hk,he',hf⟩|⟨he',hf⟩|⟨he',hf⟩)
        · have hK : M.add B (nv M 2)=suc M (suc M B) := by rw [suc,suc,add_assoc F H s,←nv_one F H s,nv_add F]
          obtain ⟨rfl,rfl⟩:=rect_unique_general F H s i off k j _ (by rw [hK];exact (F.B11 _ _).mp hk) (by rw [hK];exact (F.B11 _ _).mp hj) (he'.symm.trans he)
          exact (hr' f v).mp hf
        · exact False.elim (hrow.2 he')
        · exact False.elim ((strict_le_trans F H s _ _ _ hrow (le_suc F _ _ (le_refl F _))).2 he')
      · intro hv;exact Or.inl ⟨off,ho,j,hj,he,(hr' f v).mpr hv⟩
  · refine ⟨unitI M (M.add W (nv M 2)) M.one,Or.inr (Or.inr (Or.inl ⟨he,rfl⟩)),?_⟩
    intro f v
    constructor
    · rintro (⟨i,hi,j,hj,he',hf⟩|⟨_,hf⟩|⟨he',hf⟩)
      · exact False.elim ((row_index_realI F H s B i j d hi hj).2 (he'.symm.trans he))
      · exact hf
      · exact False.elim (((F.B11 _ _).mp (le_refl F _)).2 (he.symm.trans he'))
    · intro hv;exact Or.inr (Or.inl ⟨he,hv⟩)
  · refine ⟨pairI M (suc M (M.add W (mspan M B d))) M.one (suc M (M.add W (mspan M B d))) M.zero,
      Or.inr (Or.inr (Or.inr ⟨he,rfl⟩)),?_⟩
    intro f v
    constructor
    · rintro (⟨i,hi,j,hj,he',hf⟩|⟨he',hf⟩|⟨_,hf⟩)
      · exact False.elim ((strict_le_trans F H s _ _ _ (row_index_realI F H s B i j d hi hj) (le_suc F _ _ (le_refl F _))).2 (he'.symm.trans he))
      · exact False.elim (((F.B11 _ _).mp (le_refl F _)).2 (he'.symm.trans he))
      · exact hf
    · intro hv;exact Or.inr (Or.inr ⟨he,hv⟩)
theorem mspec_arg_boundI (d : Nat) (g : MP M) (e : Tree M)
    (hw : MWell g.W g.B d e) (hb : M.le g.W g.base) (h : mspec d g e) :
    M.le g.arg (M.add g.base (mspan M g.B d))∧M.le g.stride (mspan M g.B d) := by
  have hW:=le_trans F H s _ _ _ hb (F.B8 g.base (mspan M g.B d))
  induction d generalizing g e with
  | zero=>
    cases e with
    | atom i=>
      rcases h with ⟨_,_,hx,_,ht⟩
      rw [hx,ht];exact ⟨le_trans F H s _ _ _ hw.1 hW,F.B9 _⟩
    | constant p=>
      rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rcases h with ⟨_,_,hx,_,ht⟩ <;> rw [hx,ht] <;> exact ⟨F.B9 _,F.B9 _⟩
    | not p|all c es|any c es=>exact False.elim hw
  | succ d ih=>
    have child : ∀ i, strict M i g.B→∀ e', MWell g.W g.B d e'→mspec d (g.child d i) e'→
        M.le g.arg (M.add g.base (mspan M g.B (d+1)))∧M.le g.stride (mspan M g.B (d+1)) := by
      intro i hi e' hwell hs
      have hb' : M.le g.W (g.child d i).base := le_trans F H s _ _ _ hb (child_loI F H s _ _ _ _).1
      obtain ⟨ha,ht⟩:=ih (g.child d i) e' hwell hb' hs (le_trans F H s _ _ _ hb' (F.B8 _ _))
      exact ⟨le_trans F H s _ _ _ ha (child_hiI F H s _ _ _ _ hi),
        le_trans F H s _ _ _ ht (span_monoI F H s g.B d)⟩
    cases e with
    | atom i=>
      rcases h with ⟨_,_,hx,_,ht⟩
      rw [hx,ht];exact ⟨le_trans F H s _ _ _ hw.1 hW,F.B9 _⟩
    | constant p=>
      rcases h with ⟨_,h⟩|⟨_,h⟩ <;> rcases h with ⟨_,_,hx,_,ht⟩ <;> rw [hx,ht] <;> exact ⟨F.B9 _,F.B9 _⟩
    | not p=>
      have hi:=pos_of_one_leI F H s _ hw.1
      rcases h with h|h
      · rcases h with ⟨_,_,hx,_,ht⟩
        rw [hx,ht]
        exact ⟨le_trans F H s _ _ _ (F.B8 _ _) (child_hiI F H s _ _ _ _ hi),F.B9 _⟩
      · exact child M.zero hi p hw.2 h
    | all c es|any c es=>
      rcases h with h|⟨i,hi,h⟩
      · rcases h with ⟨_,_,hx,_,ht⟩
        rw [hx,ht]
        exact ⟨add_le_add_left F H s _ _ _ (one_le_of_posI F H s _ (span_posI F H s _ _)),span_monoI F H s _ _⟩
      · exact child i (strict_le_trans F H s _ _ _ hi hw.1) (es i) (hw.2 i hi) h

def commonU (M : Model) (W B : M.Num) (d : Nat) :=
  M.add (M.add (M.add W (mspan M B d)) B) (nv M 8)
def commonName (M : Model) (U : M.Num) := M.add (M.add U (nv M 2)) (M.mul U U)
def commonLen (M : Model) (U : M.Num) :=
  M.add (recordBodyI M (commonName M U) (prefixBoundI M (commonName M U) U U)) (nv M 6)
def commonD (M : Model) (U : M.Num) := M.add (M.add (commonLen M U) (commonName M U)) U

structure RecSmall (M : Model) (U : M.Num) (r : MRec M) : Prop where
  hn : M.le r.hn (commonName M U)
  hp : r.hp=M.zero∨r.hp=M.one
  x : M.le r.x (commonName M U)
  step : M.le r.step U
  count : M.le r.count U
  pol : r.pol=M.zero∨r.pol=M.one

theorem le_common_name (U : M.Num) : M.le U (commonName M U) :=
  le_trans F H s _ _ _ (F.B8 _ _) (F.B8 _ _)

theorem unit_smallI (U y p : M.Num) (hy : M.le y (commonName M U)) (hp : p=M.zero∨p=M.one) :
    RecSmall M U (unitI M y p) :=
  ⟨hy,hp,F.B9 _,F.B9 _,F.B9 _,Or.inl rfl⟩

theorem pair_smallI (U y p x q : M.Num) (hy : M.le y (commonName M U)) (hx : M.le x (commonName M U))
    (hp : p=M.zero∨p=M.one) (hq : q=M.zero∨q=M.one) (hu : M.le M.one U) :
    RecSmall M U (pairI M y p x q) :=
  ⟨hy,hp,hx,F.B9 _,hu,hq⟩

theorem idle_smallI (U : M.Num) : RecSmall M U (idleI M) :=
  unit_smallI F H s U _ _ (F.B9 _) (Or.inl rfl)

theorem gate_smallI (U y k x c t j : M.Num)
    (hy : M.le y U) (hx : M.le x U) (hc : M.le c U) (ht : M.le t U) (hj : M.le j U)
    (hu : M.le M.one U) : RecSmall M U (gateRecordI M y k x c t j) := by
  have hy' : M.le (M.add y (nv M 2)) (commonName M U) :=
    le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ hy) (F.B8 _ _)
  have hx' : M.le (M.add x (nv M 2)) (commonName M U) :=
    le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ hx) (F.B8 _ _)
  have hxx : M.le (M.add (M.add x (nv M 2)) (M.mul j t)) (commonName M U) :=
    le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ (add_le_add_right F H s _ _ _ hx))
      (add_le_add_left F H s _ _ _ (le_trans F H s _ _ _ (mul_mono F H s _ _ _ hj) (mul_mono_left F H s _ _ _ ht)))
  unfold gateRecordI
  dsimp only
  split <;> try split
  all_goals repeat' first | split | apply unit_smallI F H s | apply pair_smallI F H s | apply idle_smallI F H s
  all_goals first | exact hy' | exact hx' | exact hxx | exact hu | exact Or.inl rfl | exact Or.inr rfl | exact F.B9 _ |
    exact ⟨hy',Or.inr rfl,hx',ht,hc,Or.inl rfl⟩ | exact ⟨hy',Or.inl rfl,hx',ht,hc,Or.inr rfl⟩

theorem common_len_boundI (U : M.Num) (r : MRec M) (hr : RecSmall M U r) :
    M.le (M.add (recordBodyI M r.hn (prefixBoundI M r.x r.step r.count)) (nv M 6)) (commonLen M U) := by
  have hc:=hr.count
  have h1:=mul_mono F H s r.count U (M.add r.x (nv M 3)) hc
  have h2:=mul_mono_left F H s (M.add r.x (nv M 3)) (M.add (commonName M U) (nv M 3)) U (add_le_add_right F H s _ _ _ hr.x)
  have h3:=mul_mono F H s r.count U r.count hc
  have h4:=mul_mono_left F H s _ _ U hc
  have h5:=mul_mono F H s r.step U (M.mul r.count r.count) hr.step
  have h6:=mul_mono_left F H s _ _ U (le_trans F H s _ _ _ h3 h4)
  unfold commonLen recordBodyI prefixBoundI
  apply add_le_add_right F H s
  apply le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ (add_le_add_left F H s _ _ _ hr.hn))
  apply add_le_add_left F H s
  apply le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ (le_trans F H s _ _ _ h1 h2))
  exact add_le_add_left F H s _ _ _ (le_trans F H s _ _ _ h5 h6)
theorem commonU_boundsI (W B : M.Num) (d : Nat) :
    M.le (M.add W (mspan M B d)) (commonU M W B d)∧
    M.le (suc M (M.add W (mspan M B d))) (commonU M W B d)∧
    M.le (suc M B) (commonU M W B d)∧
    M.le (nv M 8) (commonU M W B d) := by
  let P:=M.add W (mspan M B d)
  have hP : M.le P (M.add P B) := F.B8 _ _
  have hB : M.le B (M.add P B) := by rw [add_comm F H s];exact F.B8 _ _
  have h1 : M.le M.one (nv M 8) := by rw [←nv_one F H s];exact nv_le F 1 8 (by decide)
  have hS : M.le (suc M (M.add P B)) (commonU M W B d) :=
    add_le_add_left F H s _ _ _ h1
  exact ⟨le_trans F H s _ _ _ hP (F.B8 _ _),
    le_trans F H s _ _ _ (suc_le_suc F _ _ hP) hS,
    le_trans F H s _ _ _ (suc_le_suc F _ _ hB) hS,
    by unfold commonU;rw [add_comm F H s _ (nv M 8)];exact F.B8 _ _⟩

theorem commonD_boundsI (U : M.Num) :
    M.le (commonLen M U) (commonD M U)∧M.le (commonName M U) (commonD M U)∧M.le U (commonD M U) := by
  have ha:=F.B8 (commonLen M U) (commonName M U)
  have hb : M.le (commonName M U) (M.add (commonLen M U) (commonName M U)) := by rw [add_comm F H s];exact F.B8 _ _
  exact ⟨le_trans F H s _ _ _ ha (F.B8 _ _),le_trans F H s _ _ _ hb (F.B8 _ _),
    by unfold commonD;rw [add_comm F H s _ U];exact F.B8 _ _⟩

theorem common_gate_allI (W B y k x c t : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e) (h : mspec d (mparam M W B W y k x c t) e) :
    M.le k (nv M 5)∧M.le x (commonU M W B d)∧M.le c (commonU M W B d)∧M.le t (commonU M W B d) := by
  let U:=commonU M W B d
  obtain ⟨hP,hP',hB,h8⟩:=commonU_boundsI F H s W B d
  have hT : M.le (mspan M B d) (M.add W (mspan M B d)) := by rw [add_comm F H s];exact F.B8 _ _
  obtain ⟨ha,ht⟩:=mspec_arg_boundI F H s d (mparam M W B W y k x c t) e hw (le_refl F W) h
  obtain ⟨hk,hc⟩:=mspec_tag_count F H s d (mparam M W B W y k x c t) e hw h
  exact ⟨hk,le_trans F H s _ _ _ ha hP,le_trans F H s _ _ _ hc (le_trans F H s _ _ _ (le_suc F _ _ (le_refl F B)) hB),
    le_trans F H s _ _ _ ht (le_trans F H s _ _ _ hT hP)⟩

theorem rowChoice_smallI (W B row : M.Num) (d : Nat) (e : Tree M) (r : MRec M) (hw : MWell W B d e)
    (hr : RowChoiceI M W B (commonD M (commonU M W B d)) row d e r) :
    RecSmall M (commonU M W B d) r := by
  let U:=commonU M W B d
  obtain ⟨hP,hP',hB,h8⟩:=commonU_boundsI F H s W B d
  have h1 : M.le M.one U := by
    apply le_trans F H s _ _ _ _ h8;rw [←nv_one F H s];exact nv_le F 1 8 (by decide)
  rcases hr with rfl|⟨off,j,ho,hj,he,k,x,c,t,hk,hx,hc,ht,hs,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact idle_smallI F H s U
  · obtain ⟨_,hx,hc,ht⟩:=common_gate_allI F H s W B (M.add W off) k x c t d e hw hs
    exact gate_smallI F H s U _ _ _ _ _ _
      (le_trans F H s _ _ _ (add_le_add_left F H s _ _ W ho.1) hP) hx hc ht (le_trans F H s _ _ _ hj hB) h1
  · exact unit_smallI F H s U _ _ (le_trans F H s _ _ _
        (add_le_add_right F H s _ _ _ (le_trans F H s _ _ _ (F.B8 _ _) hP)) (F.B8 _ _)) (Or.inr rfl)
  · exact pair_smallI F H s U _ _ _ _ (le_trans F H s _ _ _ hP' (le_common_name F H s U))
      (le_trans F H s _ _ _ hP' (le_common_name F H s U)) (Or.inr rfl) (Or.inl rfl) h1

theorem common_field_boundsI (U : M.Num) (r : MRec M) (u a b : M.Num) (hr : RecSmall M U r)
    (h8 : M.le (nv M 8) U) (ha : RecordArithmeticI M (commonLen M U) r.hn r.x r.step r.count u a b) :
    ∀ i, i<8→M.le (fieldPick i r.hn r.hp r.x r.step r.count r.pol a b) (commonD M U) := by
  obtain ⟨hL,hN,hU⟩:=commonD_boundsI F H s U
  have h1 : M.le M.one (commonD M U) := by
    apply le_trans F H s _ _ _ _ (le_trans F H s _ _ _ h8 hU)
    rw [←nv_one F H s];exact nv_le F 1 8 (by decide)
  intro i hi
  have hc : i=0∨i=1∨i=2∨i=3∨i=4∨i=5∨i=6∨i=7 := by omega
  rcases hc with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp only [fieldPick]
  · exact le_trans F H s _ _ _ hr.hn hN
  · rcases hr.hp with hp|hp <;> rw [hp];exact F.B9 _;exact h1
  · exact le_trans F H s _ _ _ hr.x hN
  · exact le_trans F H s _ _ _ hr.step hU
  · exact le_trans F H s _ _ _ hr.count hU
  · rcases hr.pol with hp|hp <;> rw [hp];exact F.B9 _;exact h1
  · exact le_trans F H s _ _ _ ha.2.2.1 hL
  · exact le_trans F H s _ _ _ ha.2.2.2.1 (le_trans F H s _ _ _ (nv_le F 2 8 (by decide)) (le_trans F H s _ _ _ h8 hU))

/-- The exact common polynomial row capacities contain every selected marked
native record, including the root assertion, final-width tautology and idle slots. -/
theorem rowRecord_commonI (W B row : M.Num) (d : Nat) (e : Tree M)
    (hw : MWell W B d e) (hr : strict M row (rowsI M B d)) :
    let U:=commonU M W B d
    let L:=commonLen M U
    let D:=commonD M U
    ∃ r : MRec M, RowChoiceI M W B D row d e r∧RecSmall M U r∧
      ∃ u a b, RecordArithmeticI M L r.hn r.x r.step r.count u a b∧
        (∀ i,i<8→M.le (fieldPick i r.hn r.hp r.x r.step r.count r.pol a b) D)∧
        (∀ i v,i<8→(RowFieldI M W B D L row (nv M i) v d e↔v=fieldPick i r.hn r.hp r.x r.step r.count r.pol a b)) := by
  dsimp only
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  obtain ⟨r,hr1,hr2⟩:=rowRecord_existsI F H s W B D L row d e hw hr
  have hsmall:=rowChoice_smallI F H s W B row d e r hw hr1
  obtain ⟨u,a,b,ha⟩:=recordArithmetic_total F H s L r.hn r.x r.step r.count (common_len_boundI F H s U r hsmall)
  refine ⟨r,hr1,hsmall,u,a,b,ha,common_field_boundsI F H s U r u a b hsmall (commonU_boundsI F H s W B d).2.2.2 ha,?_⟩
  intro i v hi
  exact (hr2 _ _).trans (recField_exactI F H s L r u a b v i hi ha)

/-- Actual table bits are acquired by the bounded V0 table constructor;
this relation is over the complete marked string, not an external array. -/
def PopulatedTableI (M : Model) (W B D L : M.Num) (d : Nat) (e : Tree M) (Z : M.Str) : Prop :=
  M.length Z=suc M (M.mul (M.mul (rowsI M B d) (nv M 8)) (suc M D))∧
  ∀ j,strict M j (M.length Z)→(M.bit j Z↔TableCoordinateI M W B D L j d e)

theorem tableModel_existsI (d : Nat) (p : Formula) (hp : NoSE p=true) (n : NEnv M) :
    ∃ Z : M.Str,PopulatedTableI M (n 4) (n 5) (n 7) (n 6) d
      (expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) (n 4) s p) Z := by
  obtain ⟨Z,hlen,hbit⟩:=table_acquire_v0_exists M H d p n s
  let K:=M.mul (M.mul (rowsI M (n 5) d) (nv M 8)) (suc M (n 7))
  have hm : evalTerm M n s (.add (tableMarker (free 4) (free 5) (free 7) d 0) .one)=suc M K := by
    change V M n s 0 (succ (tableMarker (free 4) (free 5) (free 7) d))=suc M K
    simp only [tableMarker,tableRows,realRows,mval_succ,mval_plus,mval_times,mval_N,mval_spanE,val_free,Nat.zero_add,rowsI,realRowsI,K]
  refine ⟨Z,hlen.trans hm,?_⟩
  intro j hj
  have hj' : strict M j (evalTerm M n s (.add (tableMarker (free 4) (free 5) (free 7) d 0) .one)) := hlen ▸ hj
  rw [hbit j hj']
  have hh:=tableBit_semI M H d 0 p hp nativeν
    (free 5) (free 6) (free 7) (free 8) (free 0) (push j n) s
    (fun i=>nativeν_stable i 0) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _) (stable_free _ _)
  rw [hh]
  have he : (fun i=>V M (push j n) s 0 (nativeν i)) =
      (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) := by
    funext i
    unfold nativeν
    split <;> try rfl
    split <;> try rfl
    split <;> rfl
  rw [he]
  rfl

theorem populated_fieldI (W B D L row : M.Num) (d : Nat) (e : Tree M) (Z : M.Str)
    (hz : PopulatedTableI M W B D L d e Z) (hr : strict M row (rowsI M B d))
    (i : Nat) (hi : i<8) (v : M.Num) (hv : M.le v D) :
    M.bit (tableAddrI M D row (nv M i) v) Z↔RowFieldI M W B D L row (nv M i) v d e := by
  have hfi:=nv_le F i 7 (by omega)
  have ht:=tableCoord_insideI F H s B D row (nv M i) v d hr (nv_strict F i 8 hi) hv
  have ht':strict M (tableAddrI M D row (nv M i) v) (M.length Z) := by
    rw [hz.1]
    exact strict_le_trans F H s _ _ _ ht (le_suc F _ _ (le_refl F _))
  exact (hz.2 _ ht').trans (tableCoordinate_fieldI F H s W B D L row (nv M i) v d e hr hfi hv)

/-- The raw emitter's eight represented field witnesses are exactly the
unique entries of the selected record, with no missing rows in a model. -/
theorem rowToken_populatedI (W B D L row : M.Num) (d : Nat) (e : Tree M) (Z : M.Str)
    (hz : PopulatedTableI M W B D L d e Z) (hr : strict M row (rowsI M B d))
    (r : MRec M) (a b : M.Num)
    (hcap : ∀ i,i<8→M.le (fieldPick i r.hn r.hp r.x r.step r.count r.pol a b) D)
    (hrec : ∀ i v,i<8→(RowFieldI M W B D L row (nv M i) v d e↔v=fieldPick i r.hn r.hp r.x r.step r.count r.pol a b)) :
    ∀ j code,MRowToken M D row L j code Z↔MRecordAt M j code L r.hn r.hp r.x r.step r.count r.pol a b := by
  have read : ∀ i v,i<8→M.le v D→(M.bit (tableAddrI M D row (nv M i) v) Z↔
      v=fieldPick i r.hn r.hp r.x r.step r.count r.pol a b) :=
    fun i v hi hv=>(populated_fieldI F H s W B D L row d e Z hz hr i hi v hv).trans (hrec i v hi)
  intro j code
  constructor
  · rintro ⟨hn,hhn,bhn,hp,hhp,bhp,x,hx,bx,t,ht,bt,c,hc,bc,p,hp',bp,a',ha,ba,b',hb,bb,h⟩
    have e0:= (read 0 hn (by decide) hhn).mp bhn
    have e1:= (read 1 hp (by decide) hhp).mp (by simpa [nv_one F H s] using bhp)
    have e2:= (read 2 x (by decide) hx).mp bx
    have e3:= (read 3 t (by decide) ht).mp bt
    have e4:= (read 4 c (by decide) hc).mp bc
    have e5:= (read 5 p (by decide) hp').mp bp
    have e6:= (read 6 a' (by decide) ha).mp ba
    have e7:= (read 7 b' (by decide) hb).mp bb
    simpa only [e0,e1,e2,e3,e4,e5,e6,e7,fieldPick] using h
  · intro h
    have hh : ∀ i, (hi:i<8)→M.bit (tableAddrI M D row (nv M i)
      (fieldPick i r.hn r.hp r.x r.step r.count r.pol a b)) Z :=
      fun i hi=>(read i _ hi (hcap i hi)).mpr rfl
    exact ⟨r.hn,hcap 0 (by decide),hh 0 (by decide),r.hp,hcap 1 (by decide),
      by simpa [nv_one F H s,fieldPick] using hh 1 (by decide),r.x,hcap 2 (by decide),hh 2 (by decide),
      r.step,hcap 3 (by decide),hh 3 (by decide),r.count,hcap 4 (by decide),hh 4 (by decide),
      r.pol,hcap 5 (by decide),hh 5 (by decide),a,hcap 6 (by decide),hh 6 (by decide),b,hcap 7 (by decide),hh 7 (by decide),h⟩

theorem all_rows_populatedI (W B : M.Num) (d : Nat) (e : Tree M) (Z : M.Str)
    (hw : MWell W B d e)
    (hz : PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z) :
    ∀ row,strict M row (rowsI M B d)→
      BlockOK M M.zero (commonLen M (commonU M W B d))
        (fun j c=>MRowToken M (commonD M (commonU M W B d)) row (commonLen M (commonU M W B d)) j c Z) := by
  intro row hr
  obtain ⟨r,_,hs,u,a,b,ha,hcap,hrec⟩:=rowRecord_commonI F H s W B row d e hw hr
  have he:=rowToken_populatedI F H s W B _ _ row d e Z hz hr r a b hcap hrec
  have hblock:=recordBlockOK F H s _ r u a b ha hs.hp hs.pol
  exact ⟨fun j c h=>hblock.1 _ _ ((he j c).mp h),
    fun j hj hj'=>by obtain ⟨c,hc⟩:=hblock.2.1 _ hj hj';exact ⟨c,(he j c).mpr hc⟩,
    fun j c c' h h'=>hblock.2.2 _ _ _ ((he j c).mp h) ((he j c').mp h')⟩

open PaperI.PrefixBudget

theorem mpow_addI (A : M.Num) (i j : Nat) :
    mpow M A (i+j)=M.mul (mpow M A i) (mpow M A j) := by
  induction j with
  | zero=>simp [mpow,mul_oneI F H s]
  | succ j ih=>rw [Nat.add_succ,mpow,ih,mpow,mul_assoc F H s]

theorem mpow_mulI (A : M.Num) (i j : Nat) :
    mpow M A (i*j)=mpow M (mpow M A i) j := by
  induction j with
  | zero=>rfl
  | succ j ih=>rw [Nat.mul_succ,mpow_addI F H s,ih,mpow]

theorem mpow_ge_oneI (A : M.Num) (n : Nat) (ha : M.le M.one A) :
    M.le M.one (mpow M A n) := by
  induction n with
  | zero=>exact le_refl F _
  | succ n ih=>
    rw [mpow]
    have hh:=mul_mono F H s M.one (mpow M A n) A ih
    rw [mul_comm F H s M.one A,mul_oneI F H s] at hh
    exact le_trans F H s _ _ _ ha hh

theorem mpow_stepI (A : M.Num) (n : Nat) (ha : M.le M.one A) :
    M.le (mpow M A n) (mpow M A (n+1)) := by
  have hh:=mul_mono_left F H s M.one A (mpow M A n) ha
  rw [mul_oneI F H s] at hh;exact hh

theorem mpow_monoI (A : M.Num) (n k : Nat) (ha : M.le M.one A) (hn : n≤k) :
    M.le (mpow M A n) (mpow M A k) := by
  induction k with
  | zero=>
    have he : n=0:=by omega
    rw [he]
    exact le_refl F _
  | succ k ih=>
    by_cases h : n=k+1
    · rw [h];exact le_refl F _
    · exact le_trans F H s _ _ _ (ih (by omega)) (mpow_stepI F H s A k ha)

theorem mpow_oneI (A : M.Num) : mpow M A 1=A := by
  rw [mpow,mpow,mul_comm F H s M.one A,mul_oneI F H s]

theorem mpow_sumI (A : M.Num) (i j : Nat) (ha : M.le (nv M 2) A) :
    M.le (M.add (mpow M A i) (mpow M A j)) (mpow M A (max i j+1)) := by
  have h1 : M.le M.one A := by
    apply le_trans F H s _ _ _ _ ha;rw [←nv_one F H s];exact nv_le F 1 2 (by decide)
  let C:=mpow M A (max i j)
  have hi:=mpow_monoI F H s A i (max i j) h1 (Nat.le_max_left _ _)
  have hj:=mpow_monoI F H s A j (max i j) h1 (Nat.le_max_right _ _)
  have h:=le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ hi) (add_le_add_left F H s _ _ C hj)
  have hm:=mul_mono_left F H s (nv M 2) A C ha
  rw [mul_comm F H s C (nv M 2),doubleI F H s] at hm
  exact le_trans F H s _ _ _ h hm

theorem mpow_suc_boundI (A : M.Num) (i : Nat) (ha : M.le (nv M 2) A) :
    M.le (suc M (mpow M A i)) (mpow M A (i+1)) := by
  have h1 : M.le M.one A := by
    apply le_trans F H s _ _ _ _ ha;rw [←nv_one F H s];exact nv_le F 1 2 (by decide)
  have h:=add_le_add_left F H s M.one (mpow M A i) (mpow M A i) (mpow_ge_oneI F H s A i h1)
  have hm:=mul_mono_left F H s (nv M 2) A (mpow M A i) ha
  rw [mul_comm F H s _ (nv M 2),doubleI F H s] at hm
  exact le_trans F H s _ _ _ h hm

theorem mterm_degree_boundI (A W : M.Num) (ν : NEnv M)
    (ha : M.le (nv M 2) A) (hW : M.le W A)
    (hν : ∀ j,M.le (ν j) A) (hs : ∀ j,M.le (M.length (s j)) A) (t : NTerm) :
    M.le (mterm M ν W s t) (mpow M A (termDegree t)) := by
  have h1 : M.le M.one A := by
    apply le_trans F H s _ _ _ _ ha;rw [←nv_one F H s];exact nv_le F 1 2 (by decide)
  induction t with
  | zero=>simpa [mterm,termDegree] using F.B9 (mpow M A 1)
  | one=>simpa [mterm,termDegree,mpow_oneI F H s] using h1
  | var j=>simpa [mterm,termDegree,mpow_oneI F H s] using hν j
  | length j=>
    simp only [mterm,termDegree,mpow_oneI F H s]
    split
    · exact hW
    · exact hs j
  | add a b ih ih'=>
    simp only [mterm,termDegree]
    exact le_trans F H s _ _ _ (le_trans F H s _ _ _ (add_le_add_right F H s _ _ _ ih) (add_le_add_left F H s _ _ _ ih')) (mpow_sumI F H s A _ _ ha)
  | mul a b ih ih'=>
    simp only [mterm,termDegree,mpow_addI F H s]
    exact le_trans F H s _ _ _ (mul_mono F H s _ _ _ ih) (mul_mono_left F H s _ _ _ ih')

theorem mWell_monoI (W B B' : M.Num) (d d' : Nat) (e : Tree M)
    (hb : M.le B B') (hd : d≤d') (hw : MWell W B d e) : MWell W B' d' e := by
  induction d generalizing d' e with
  | zero=>cases e <;> cases d' <;> simp_all [MWell]
  | succ d ih=>
    cases d' with
    | zero=>omega
    | succ d'=>
      cases e with
      | atom i=>exact hw
      | constant p=>trivial
      | not e=>exact ⟨le_trans F H s _ _ _ hw.1 hb,ih d' e (by omega) hw.2⟩
      | all c es|any c es=>exact ⟨le_trans F H s _ _ _ hw.1 hb,fun i hi=>ih d' (es i) (by omega) (hw.2 i hi)⟩

theorem mWell_binaryI (W B : M.Num) (d e : Nat) (p q : Tree M)
    (hB : M.le (nv M 2) B) (hp : MWell W B d p) (hq : MWell W B e q) :
    MWell W B (max d e+1) (p.conj q)∧MWell W B (max d e+1) (p.disj q) := by
  have hp':=mWell_monoI F H s W B B d (max d e) p (le_refl F _) (Nat.le_max_left _ _) hp
  have hq':=mWell_monoI F H s W B B e (max d e) q (le_refl F _) (Nat.le_max_right _ _) hq
  constructor <;> refine ⟨hB,?_⟩ <;> intro i hi <;> dsimp only <;> split <;> assumption

/-- A single fixed polynomial exponent in the syntax bounds every branching
node of the actual old-language expansion, including nonstandard extent. -/
theorem expandM_wellI (A W : M.Num) (ν : NEnv M) (ha : M.le (nv M 2) A)
    (hW : M.le W A) (hν : ∀ j,M.le (ν j) A) (hs : ∀ j,M.le (M.length (s j)) A) (p : Formula) :
    MWell W (mpow M A (fanDegree p)) (formulaDepth p) (expandM M ν W s p) := by
  have h1 : M.le M.one A := by
    apply le_trans F H s _ _ _ _ ha;rw [←nv_one F H s];exact nv_le F 1 2 (by decide)
  induction p generalizing A ν with
  | falsum|truth|eq|le|strEq=>simp [expandM,MWell]
  | bit t i =>
    simp only [expandM]
    split
    · split
      · assumption
      · trivial
    · trivial
  | not p ih=>
    have hh:=ih A ν ha hW hν hs h1
    simp only [expandM,formulaDepth,fanDegree,MWell]
    have hB:=mpow_monoI F H s A (fanDegree p) (max 1 (fanDegree p)) h1 (Nat.le_max_right _ _)
    exact ⟨mpow_ge_oneI F H s _ _ h1,mWell_monoI F H s W _ _ _ _ _ hB (Nat.le_refl _) hh⟩
  | and p q ih ih'|or p q ih ih'|implies p q ih ih'=>
    let B:=mpow M A (max 1 (max (fanDegree p) (fanDegree q)))
    have hB : M.le (nv M 2) B := le_trans F H s _ _ _ ha (by
      rw [←mpow_oneI F H s A];exact mpow_monoI F H s A _ _ h1 (Nat.le_max_left _ _))
    have hp:=mWell_monoI F H s W _ B _ _ _ (mpow_monoI F H s A _ _ h1 (by omega : fanDegree p≤max 1 (max (fanDegree p) (fanDegree q)))) (Nat.le_refl _) (ih A ν ha hW hν hs h1)
    have hq:=mWell_monoI F H s W _ B _ _ _ (mpow_monoI F H s A _ _ h1 (by omega : fanDegree q≤max 1 (max (fanDegree p) (fanDegree q)))) (Nat.le_refl _) (ih' A ν ha hW hν hs h1)
    first
    | exact (mWell_binaryI F H s W B _ _ _ _ hB hp hq).1
    | exact (mWell_binaryI F H s W B _ _ _ _ hB hp hq).2
    | exact (mWell_binaryI F H s W B (formulaDepth p+1) _ (.not _) _ hB ⟨mpow_ge_oneI F H s _ _ h1,hp⟩ hq).2
  | allLE t p ih|someLE t p ih=>
    let k:=termDegree t+1
    let A':=mpow M A k
    have hAA : M.le A A' := by rw [←mpow_oneI F H s A];exact mpow_monoI F H s A _ _ h1 (by dsimp [k];omega)
    have hA' := le_trans F H s _ _ _ ha hAA
    have ht:=mterm_degree_boundI F H s A W ν ha hW hν hs t
    have hc : M.le (suc M (mterm M ν W s t)) A' :=
      le_trans F H s _ _ _ (suc_le_suc F _ _ ht) (mpow_suc_boundI F H s A _ ha)
    let B:=mpow M A (max k (k*fanDegree p))
    have hB := mpow_monoI F H s A k (max k (k*fanDegree p)) h1 (Nat.le_max_left _ _)
    have hchild : M.le (mpow M A' (fanDegree p)) B := by
      unfold A' B;rw [←mpow_mulI F H s]
      exact mpow_monoI F H s A _ _ h1 (Nat.le_max_right _ _)
    have hh : ∀ i,strict M i (suc M (mterm M ν W s t))→MWell W B (formulaDepth p) (expandM M (push i ν) W s p) := by
      intro i hi
      have hv : ∀ j,M.le (push i ν j) A' := by
        intro j;cases j with
        | zero=>exact le_trans F H s _ _ _ hi.1 hc
        | succ j=>exact le_trans F H s _ _ _ (hν j) hAA
      exact mWell_monoI F H s W _ B _ _ _ hchild (Nat.le_refl _) (ih A' (push i ν) hA' (le_trans F H s _ _ _ hW hAA) hv (fun j=>le_trans F H s _ _ _ (hs j) hAA) (le_trans F H s _ _ _ h1 hAA))
    exact ⟨le_trans F H s _ _ _ hc hB,hh⟩

theorem commonLen_posI (U : M.Num) : strict M M.zero (commonLen M U) := by
  apply le_strict_trans F H s _ _ _ (F.B9 (recordBodyI M (commonName M U) (prefixBoundI M (commonName M U) U U)))
  unfold commonLen
  have h:=add_strict_left F H s M.zero (nv M 6) (recordBodyI M (commonName M U) (prefixBoundI M (commonName M U) U U)) (nv_strict F 0 6 (by decide))
  simpa [F.B3] using h

/-- Fully marked raw word and its represented table both exist in bare V0,
and every physical row decodes exactly to its actual selected record. -/
theorem emitted_populated_modelI (d : Nat) (p : Formula) (hp : NoSE p=true) (n : NEnv M)
    (hL : n 6=commonLen M (commonU M (n 4) (n 5) d))
    (hD : n 7=commonD M (commonU M (n 4) (n 5) d))
    (hw : MWell (n 4) (n 5) d
      (expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) (n 4) s p)) :
    let W:=n 4
    let B:=n 5
    let L:=n 6
    let D:=n 7
    let e:=expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) W s p
    let rows:=rowsI M B d
    ∃ Z V : M.Str,PopulatedTableI M W B D L d e Z∧
      M.length V=suc M (MMarkerAddr M rows L)∧
      (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z))∧
      (∀ row,strict M row rows→∃ r : MRec M,RowChoiceI M W B D row d e r∧
        ∀ A : M.Str,¬M.bit M.zero A→¬M.bit M.one A→
        (RawHitI M (PhysicalRowCode M V L row) (fun i=>M.bit i A)↔MRecSat M (fun i=>M.bit i A) r)) := by
  dsimp only
  let W:=n 4
  let B:=n 5
  let L:=n 6
  let D:=n 7
  let e:=expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) W s p
  let rows:=rowsI M B d
  obtain ⟨Z,hZ⟩:=tableModel_existsI F H s d p hp n
  change PopulatedTableI M W B D L d e Z at hZ
  have hZ':PopulatedTableI M W B (commonD M (commonU M W B d)) (commonLen M (commonU M W B d)) d e Z := by
    rw [←hL,←hD];exact hZ
  have hrows:=all_rows_populatedI F H s W B d e Z hw hZ'
  change L=commonLen M (commonU M W B d) at hL
  change D=commonD M (commonU M W B d) at hD
  have hrows':∀ row,strict M row rows→BlockOK M M.zero L (fun j c=>MRowToken M D row L j c Z) := by
    rw [hL,hD];exact hrows
  obtain ⟨V,hV,hbits⟩:=represented_raw_tokens M H D rows L Z
  refine ⟨Z,V,hZ,hV,by rw [hV];exact hbits,?_⟩
  intro row hr
  obtain ⟨r,hr1,hs,u,a,b,ha,hcap,hrec⟩:=rowRecord_commonI F H s W B row d e hw hr
  have he:=rowToken_populatedI F H s W B _ _ row d e Z hZ' hr r a b hcap hrec
  have hLpos : strict M M.zero L := by rw [hL];exact commonLen_posI F H s _
  refine ⟨r,by change RowChoiceI M W B D row d e r;rw [hD];exact hr1,?_⟩
  intro A h0 h1
  exact physical_raw_clause_satI F H s D rows L row Z V A r u a b hLpos hrows' hbits hr
    (by rw [hL];exact ha) hs.hp hs.pol (by rw [hD,hL];exact he) h0 h1

theorem rowChoice_satI (W B D row : M.Num) (d : Nat) (e : Tree M) (r : MRec M)
    (A : M.Num→Prop) (h0 : ¬A M.zero) (hslots : MSlotsCheck M W B W d e A)
    (hroot : A (M.add W (nv M 2))) (hr : RowChoiceI M W B D row d e r) :
    MRecSat M A r := by
  rcases hr with rfl|⟨off,j,ho,hj,he,k,x,c,t,hk,hx,hc,ht,hs,rfl⟩|⟨_,rfl⟩|⟨_,rfl⟩
  · exact idleISat F H s A h0
  · have he' : M.add B (nv M 2)=suc M (suc M B) := by rw [suc,suc,add_assoc F H s,←nv_one F H s,nv_add F]
    exact hslots _ _ _ _ _ hs j (by rw [he'];exact (F.B11 _ _).mp hj)
  · rw [unitISat F];simp [hroot]
  · rw [pairISat F H s]
    by_cases h : A (suc M (M.add W (mspan M B d)))
    · exact Or.inl (by simp [h])
    · exact Or.inr (by simp [h,(one_ne_zero F H s).symm])

/-- Actual trace truth implies satisfiability of every physical emitted
record under a represented assignment. This includes the positive root unit
and width tautology; the reserved false units are established separately. -/
theorem formula_physical_rows_forwardI (p : Formula) (hp : NoSE p=true) (A q w m t : M.Num)
    (hA : M.le (nv M 2) A) (hq : M.le q A) (hw' : M.le w A)
    (hm : M.le m A) (ht : M.le t A)
    (hs : ∀ j,M.le (M.length (s j)) A)
    (htrue : Eval M (fun i=>if i=0 then q else if i=1 then w else if i=2 then m else t) s
      p) :
    let W:=M.length (s 1)
    let d:=formulaDepth p
    let B:=mpow M A (fanDegree p)
    let U:=commonU M W B d
    let L:=commonLen M U
    let D:=commonD M U
    let rows:=rowsI M B d
    ∃ Z V Vassign : M.Str,
      M.length V=suc M (MMarkerAddr M rows L)∧
      (∀ j,strict M j (M.length V)→(M.bit j V↔MEmitBit M D rows L j Z))∧
      M.length Vassign=suc M (M.add (M.add W (mspan M B d)) (nv M 2))∧
      ¬M.bit M.zero Vassign∧¬M.bit M.one Vassign∧
      (∀ i,strict M i W→(M.bit (M.add i (nv M 2)) Vassign↔M.bit i (s 1)))∧
      (∀ row,strict M row rows→RawHitI M (PhysicalRowCode M V L row) (fun i=>M.bit i Vassign)) := by
  dsimp only
  let W:=M.length (s 1)
  let d:=formulaDepth p
  let B:=mpow M A (fanDegree p)
  let U:=commonU M W B d
  let L:=commonLen M U
  let D:=commonD M U
  let rows:=rowsI M B d
  let ν : NEnv M:=fun i=>if i=0 then q else if i=1 then w else if i=2 then m else t
  let n : NEnv M:=fun i=>if i=0 then q else if i=1 then w else if i=2 then m else if i=3 then t else
      if i=4 then W else if i=5 then B else if i=6 then L else D
  have hv : ∀ i,M.le (ν i) A := by intro i;unfold ν;split <;> first | assumption | split <;> first | assumption | split <;> assumption
  have hwell : MWell W B d (expandM M ν W s p):=expandM_wellI F H s A W ν hA (hs 1) hv hs p
  have he : (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3))=ν := by
    funext i
    by_cases h : i=0
    · simp [ν,n,h]
    · by_cases h1 : i=1
      · simp [ν,n,h,h1]
      · by_cases h2 : i=2 <;> simp [ν,n,h,h1,h2]
  have hwell' : MWell (n 4) (n 5) d (expandM M (fun i=>n (if i=0 then 0 else if i=1 then 1 else if i=2 then 2 else 3)) (n 4) s p) := by
    rw [he];exact hwell
  obtain ⟨Z,V,_,hV,hbits,hrows⟩:=emitted_populated_modelI F H s d p hp n rfl rfl hwell'
  obtain ⟨G,hG,hg,hvG⟩:=represented_values_exist M H ν s B d p hp hwell
  obtain ⟨VA,hVA,h0,h1,hshift0⟩:=shifted_assignment_exists M H G (M.add W (mspan M B d))
  have hv' : ValueAgreement M W B W d (expandM M ν W s p) (fun i=>M.bit i (s 1)) (fun i=>M.bit (M.add i (nv M 2)) VA) :=
    fun i hi hj=>(hshift0 i hj).trans (hvG i hi hj)
  have hshift : ∀ i,strict M i W→(M.bit (M.add i (nv M 2)) VA↔M.bit i (s 1)) :=
    fun i hi=>(hshift0 i (strict_le_trans F H s _ _ _ hi (F.B8 _ _))).trans (hg i hi)
  have hcheck := valueAgreement_check F H s W B W d (expandM M ν W s p) _ _ hwell hshift hv'
  have hslots := (slotsCheck_iff F H s W B W d (expandM M ν W s p) (fun i=>M.bit i VA) hwell h0).mpr hcheck
  have hroot := (mgateCheck_sound W B W d (expandM M ν W s p) _ hwell hcheck).trans
    ((tree_eval_localI W B d (expandM M ν W s p) hwell _ _ hshift).trans
      (expandM_trace F H s ν (s 1) p hp))
  rw [replaceTrace_self] at hroot
  refine ⟨Z,V,VA,hV,hbits,hVA,h0,h1,hshift,?_⟩
  intro row hr
  obtain ⟨r,hr',he'⟩:=hrows row hr
  apply (he' VA h0 h1).mpr
  rw [he] at hr'
  exact rowChoice_satI F H s W B D row d (expandM M ν W s p) r (fun i=>M.bit i VA) h0 hslots (hroot.mpr htrue) hr'

theorem physical_units_exactI (D rows L : M.Num) (Z V : M.Str)
    (hRows : ∀ row,strict M row rows→BlockOK M M.zero L (fun j c=>MRowToken M D row L j c Z))
    (hbits : ∀ j,strict M j (suc M (MMarkerAddr M rows L))→(M.bit j V↔MEmitBit M D rows L j Z))
    (j c : M.Num) (hj : strict M j (nv M 11)) (hc : M.le c (nv M 5)) :
    RawCodeI M V j c↔MUnitToken M j c := by
  have ht : strict M j (MTokenCount M rows L) := strict_le_trans F H s _ _ _ hj (F.B8 _ _)
  have he := fullToken_uniqueI F H s D rows L Z hRows
  constructor
  · intro h
    obtain ⟨c',hc'⟩:=(unitBlockOKI F H s).2.1 j (F.B9 _) (by rwa [zero_add F H s])
    have hf : MFullToken M D rows L j c' Z := Or.inl hc'
    have hb:=fullToken_boundI F H s D rows L j c' Z hf
    have h' := emitted_rawCodeI F H s D rows L Z V hbits he j c' ht hb hf
    have hh:=rawCode_uniqueI F H s V j c c' hc hb h h'
    rwa [hh]
  · intro h
    exact emitted_rawCodeI F H s D rows L Z V hbits he j c ht hc (Or.inl h)

end Population
#print axioms recField_exactI
#print axioms nodeRecord_existsI
#print axioms row_index_realI
#print axioms row_indicesI
#print axioms rowRecord_existsI
#print axioms mspec_arg_boundI
#print axioms le_common_name
#print axioms unit_smallI
#print axioms pair_smallI
#print axioms idle_smallI
#print axioms gate_smallI
#print axioms common_len_boundI
#print axioms commonU_boundsI
#print axioms commonD_boundsI
#print axioms common_gate_allI
#print axioms rowChoice_smallI
#print axioms common_field_boundsI
#print axioms rowRecord_commonI
#print axioms tableModel_existsI
#print axioms populated_fieldI
#print axioms rowToken_populatedI
#print axioms all_rows_populatedI
#print axioms mpow_addI
#print axioms mpow_mulI
#print axioms mpow_ge_oneI
#print axioms mpow_stepI
#print axioms mpow_monoI
#print axioms mpow_oneI
#print axioms mpow_sumI
#print axioms mpow_suc_boundI
#print axioms mterm_degree_boundI
#print axioms mWell_monoI
#print axioms mWell_binaryI
#print axioms expandM_wellI
#print axioms commonLen_posI
#print axioms emitted_populated_modelI
#print axioms rowChoice_satI
#print axioms formula_physical_rows_forwardI
#print axioms physical_units_exactI
end PaperI.PrefixPopulate
