import PaperIPumpingFields1074

namespace ATG.PaperIPumpingRaw1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATGPaperIIIModEntail ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith
open ATG.PaperIPumpingPrefix1074 ATG.PaperIPumpingRuleRows1074 ATG.PaperIPumpingModelParse1073
open ATG.PaperIPumpingFields1074 ATG.GuardedResourcePrograms ATGPaperIIICNBarePow

def FieldBits (M : Model) (D : M.Str) (q w r f t : M.Num) : Prop :=
  ∃ x,M.le x q ∧ ∃ y,M.le y q ∧
    M.bit (idxM M (offsetM M q w r f) t x) D ∧
    M.bit (idxM M (offsetM M q w r f) (suc M t) y) D ∧
    y=suc M (M.add x x)

def RawRow (M : Model) (D : M.Str) (J q w i r : M.Num) : Prop :=
  (i=startM M q w r ∧ ∃ a b,Data M J r a b M.one) ∨
  (∃ f,M.le f (twoM M) ∧ ∃ t,strict M t w ∧
     i=M.add (offsetM M q w r f) t ∧ FieldBits M D q w r f t)

def rawSelector : Formula :=
  let i:=free 0; let J:=free 1; let q:=free 2; let w:=free 3
  let m:=add (add J J) (lit 1)
  (or (lt i q) (or (eq i (startE q w m))
    (ex m fun r=>conj [lt r m,or
      (conj [eq i (startE q w r),ex q fun a=>ex q fun b=>dataAt J r a b (lit 1)])
      (ex (lit 2) fun f=>ex w fun t=>conj [lt t w,
        eq i (add (offsetE q w r f) t),
        ex q fun x=>ex q fun y=>conj [
          bit (idxE (offsetE q w r f) t x) 0,
          bit (idxE (offsetE q w r f) (add t (lit 1)) y) 0,
          eq y (add (add x x) (lit 1))]])]))) 0

variable {M : Model} (A : BasicFacts M) (HV : Satisfies M V0.Axiom) (ss : SEnv M)
include A HV ss

theorem rawSelector_eval (ns : NEnv M) (hJ : M.le M.one (ns 1)) (hq : ns 2=suc M (ns 1)) :
    Eval M ns ss rawSelector ↔
      strict M (ns 0) (ns 2) ∨ ns 0=startM M (ns 2) (ns 3) (rows M (ns 1)) ∨
      ∃ r,strict M r (rows M (ns 1)) ∧ RawRow M (ss 0) (ns 1) (ns 2) (ns 3) (ns 0) r := by
  simp only [rawSelector,RawRow,FieldBits,conj,ex,lt,le,eq,add,mul,free,lit,bit,
    GrammarParseFormula.and,GrammarParseFormula.or,idxE,pair,startE,offsetE,strideE,dataAt,
    Eval,pairT_model,numVal_eq,evalTerm,push,Nat.zero_add,nv_one A HV ss,two_eq M HV ss,
    three_eq M HV ss,show nv M 0=M.zero from rfl,rows,suc,strict,V0.lt,Data,idxM,
    offsetM,startM,strideM,and_true]
  constructor
  · rintro (h|h|⟨r,hr,hR,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨r,hR,?_⟩)
      rcases h with ⟨he,a,ha,b,hb,hd⟩|⟨f,hf,t,ht,hT,he,hb⟩
      · exact Or.inl ⟨he,a,b,hd⟩
      · exact Or.inr ⟨f,hf,t,hT,he,hb⟩
  · rintro (h|h|⟨r,hr,h⟩)
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · refine Or.inr (Or.inr ⟨r,hr.1,hr,?_⟩)
      rcases h with ⟨he,a,b,hd⟩|⟨f,hf,t,hT,he,hb⟩
      · have hD : Data M (ns 1) r a b M.one := by simpa only [Data,suc,strict,and_true] using hd
        have H := data_bounds A HV ss (ns 1) r a b M.one hJ hD
        have hjq : M.le (ns 1) (ns 2) := hq.symm ▸ le_suc A _ _ (le_refl A _)
        exact Or.inl ⟨he,a,le_trans A HV ss _ _ _ H.1 hjq,b,le_trans A HV ss _ _ _ H.2.1 hjq,hd⟩
      · exact Or.inr ⟨f,hf,t,hT.1,hT,he,hb⟩

def rawPos (M : Model) (q w r d : M.Num) := M.add (startM M q w r) d

theorem rawPos_split (q w r d : M.Num) :
    rawPos M q w r d=M.add (M.add q (twoM M)) (M.add (M.mul r (strideM M w)) d) := by
  simp [rawPos,startM,add_assoc A HV ss]

theorem offset_plus (q w r f t : M.Num) :
    M.add (offsetM M q w r f) t=rawPos M q w r (M.add M.one (M.add (M.mul f w) t)) := by
  simp [offsetM,rawPos,suc,add_assoc A HV ss]

theorem rawPos_unique (q w r r' d d' : M.Num)
    (hd : strict M d (strideM M w)) (hd' : strict M d' (strideM M w))
    (he : rawPos M q w r d=rawPos M q w r' d') : r=r'∧d=d' := by
  rw [rawPos_split A HV ss,rawPos_split A HV ss] at he
  exact rect_unique_general A HV ss r r' d d' (strideM M w) hd hd'
    (add_cancel_left A HV ss _ _ _ he)

theorem stride_pos (w : M.Num) : strict M M.zero (strideM M w) := by
  have h : M.le M.one (strideM M w) := by
    have h1 : M.le M.one (twoM M) := A.B8 _ _
    have h2 : M.le (twoM M) (strideM M w) := by unfold strideM; rw [add_comm A HV ss]; exact A.B8 _ _
    exact le_trans A HV ss _ _ _ h1 h2
  exact strict_le_trans A HV ss _ _ _ (one_positive A HV ss) h

theorem rawPos_before (q w r m d : M.Num) (hr : strict M r m)
    (hd : strict M d (strideM M w)) : strict M (rawPos M q w r d) (startM M q w m) := by
  rw [rawPos_split A HV ss,startM]
  have h := rect_inside_general A HV ss r r d (strideM M w) (le_refl A _) hd
  have h2 := mul_mono A HV ss _ _ (strideM M w) (suc_le_of_strict A _ _ hr)
  exact add_strict_left A HV ss _ _ _ (strict_le_trans A HV ss _ _ _ h h2)

theorem rawPos_after_header (q w r d : M.Num) :
    M.le (M.add q (twoM M)) (rawPos M q w r d) := by
  rw [rawPos_split A HV ss]; exact A.B8 _ _

theorem row_before (D : M.Str) (J q w i r : M.Num) (hr : strict M r (rows M J))
    (H : RawRow M D J q w i r) : strict M i (startM M q w (rows M J)) := by
  rcases H with ⟨he,h⟩|⟨f,hf,t,ht,he,h⟩
  · rw [he,←show rawPos M q w r M.zero=startM M q w r by simp [rawPos,A.B3]]
    exact rawPos_before A HV ss _ _ _ _ _ hr (stride_pos A HV ss _)
  · rw [he,offset_plus A HV ss]
    exact rawPos_before A HV ss _ _ _ _ _ hr (slot_inside A HV ss w f t hf ht.1)

theorem raw_create (D : M.Str) (J q w : M.Num) (hJ : M.le M.one J) (hq : q=suc M J) :
    ∃ G : M.Str, M.length G=suc M (startM M q w (rows M J)) ∧
      ∀ i,M.bit i G↔(strict M i q ∨ i=startM M q w (rows M J) ∨
        ∃ r,strict M r (rows M J) ∧ RawRow M D J q w i r) := by
  let s : SEnv M:=fun _=>D
  let ns : NEnv M:=fun i=>if i=0 then J else if i=1 then q else w
  let lim:=suc M (startM M q w (rows M J))
  obtain ⟨G,hG,h⟩ := comprehension_of_satisfies M HV rawSelector ns s lim
  have he (i : M.Num) (hi : strict M i lim) :
      M.bit i G↔(strict M i q ∨ i=startM M q w (rows M J) ∨
        ∃ r,strict M r (rows M J) ∧ RawRow M D J q w i r) := by
    rw [h i hi,rawSelector_eval (basic_facts M HV s) HV s _ hJ hq]; rfl
  have hmarker := (he (startM M q w (rows M J)) ((A.B11 _ _).mp (le_refl A _))).mpr (Or.inr (Or.inl rfl))
  have hlen := A.B7 _ _ hG (suc_le_of_strict A _ _ (A.L1 _ _ hmarker))
  refine ⟨G,hlen,?_⟩
  intro i
  constructor
  · intro hb
    exact (he i (strict_le_trans A HV ss _ _ _ (A.L1 _ _ hb) hG)).mp hb
  · intro hb
    apply (he i ?_).mpr hb
    rcases hb with hq'|rfl|⟨r,hr,ht⟩
    · have hqStart : M.le q (startM M q w (rows M J)) :=
        le_trans A HV ss _ _ _ (A.B8 _ _) (A.B8 _ _)
      exact (A.B11 _ _).mp (le_trans A HV ss _ _ _ hq'.1 hqStart)
    · exact (A.B11 _ _).mp (le_refl A _)
    · exact (A.B11 _ _).mp (row_before A HV ss D J q w i r hr ht).1

#print axioms rawSelector_eval
#print axioms rawPos_split
#print axioms offset_plus
#print axioms rawPos_unique
#print axioms stride_pos
#print axioms rawPos_before
#print axioms rawPos_after_header
#print axioms row_before
#print axioms raw_create
end ATG.PaperIPumpingRaw1074
