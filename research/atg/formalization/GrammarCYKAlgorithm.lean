import GrammarClosedTree

/-! Explicit executable bottom-up complete CYK evaluator. The table is
an ordinary list of addressed Boolean entries, rebuilt from the previous
stage; no classical search for a derivation is used. -/
namespace ATG.GrammarCYKAlgorithm
open ATG.GrammarRecords ATG.GrammarCYK ATG.NonstandardStrings

abbrev Entry := Nat × Nat × Nat × Bool

def lookup (L : List Entry) (a i j : Nat) : Bool :=
  L.any (fun x=>x.1==a && x.2.1==i && x.2.2.1==j && x.2.2.2)

def cell (rs : List Rule) (F : List Bool) (n a i j : Nat) (L : List Entry) : Bool :=
  rs.any fun r=>match r with
    | .terminal b t => b==a && j==i+1 && F[i]?.getD false==t
    | .binary x b c => x==a && (List.range (n+1)).any (fun k=>
      decide (i<k ∧ k< j) && lookup L b i k && lookup L c k j)

def stage (q n : Nat) (rs : List Rule) (F : List Bool) : Nat → List Entry
  | 0 => []
  | k+1 =>
    let L := stage q n rs F k
    (List.range q).flatMap fun a=> (List.range (n+1)).flatMap fun i=>
      (List.range (n+1)).map fun j=>(a,i,j,cell rs F n a i j L)

theorem stage_length (q n : Nat) (rs : List Rule) (F : List Bool) (k : Nat) :
    (stage q n rs F k).length≤ q*(n+1)*(n+1) := by
  cases k
  · simp [stage]
  · simp [stage,List.length_flatMap,List.length_map,List.length_range,Nat.mul_assoc]

theorem stage_lookup (q n : Nat) (rs : List Rule) (F : List Bool) (k a i j : Nat)
    (ha : a< q) (hi : i≤ n) (hj : j≤ n) :
    lookup (stage q n rs F (k+1)) a i j=true ↔
      cell rs F n a i j (stage q n rs F k)=true := by
  simp only [stage,lookup,List.any_eq_true,List.mem_flatMap,List.mem_map,List.mem_range,
    Bool.and_eq_true,beq_iff_eq,Prod.mk.injEq]
  constructor
  · rintro ⟨x,⟨a',ha',i',hi',j',hj',rfl⟩,⟨⟨hA,hI⟩,hJ⟩,h⟩
    change a'=a at hA
    change i'=i at hI
    change j'=j at hJ
    subst a' i' j'
    exact h
  · intro h
    exact ⟨(a,i,j,cell rs F n a i j (stage q n rs F k)),⟨a,ha,i,by omega,j,by omega,rfl⟩,
      ⟨⟨rfl,rfl⟩,rfl⟩,h⟩

theorem cell_value (q n : Nat) (rs : List Rule) (F : List Bool) (L : List Entry)
    (hv : ∀ r∈rs,ValidRule q r) (hF : n≤F.length)
    (a i j : Nat) (ha : a< q) (hi : i< j) (hj : j≤ n)
    (hL : ∀ b< q,∀ u v,u<v → v≤ n → v-u< j-i →
      (lookup L b u v=true ↔ Derive rs b (slice F u v))) :
    cell rs F n a i j L=true ↔ Derive rs a (slice F i j) := by
  constructor
  · intro h
    obtain ⟨r,hr,he⟩ := List.any_eq_true.mp h
    cases r with
    | terminal b t =>
      simp only [Bool.and_eq_true,beq_iff_eq] at he
      obtain ⟨⟨rfl,hj'⟩,ht⟩ := he
      subst j
      rw [ATG.GrammarParseNodes.leaf_slice _ _ (by omega),ht]
      exact Derive.leaf hr
    | binary x b c =>
      simp only [Bool.and_eq_true,beq_iff_eq,List.any_eq_true,List.mem_range,decide_eq_true_eq] at he
      obtain ⟨rfl,k,hk,⟨⟨hik,hkj⟩,hl⟩,hh⟩ := he
      have hnames := hv _ hr
      change _ ∧ b<q ∧ c<q at hnames
      rw [slice_split _ _ k _ (by omega) (by omega)]
      exact Derive.branch hr
        ((hL b hnames.2.1 i k hik (by omega) (by omega)).mp hl)
        ((hL c hnames.2.2 k j hkj hj (by omega)).mp hh)
  · intro h
    rcases split_derive hi (hj.trans hF) h with ⟨he,t,ht,hr⟩|⟨b,c,k,hik,hkj,hr,hb,hc⟩
    · subst j
      rw [ATG.GrammarParseNodes.leaf_slice _ _ (by omega)] at ht
      have ht' : F[i]?.getD false=t := by simpa using ht
      exact List.any_eq_true.mpr ⟨.terminal a t,hr,by simp [ht']⟩
    · have hnames := hv _ hr
      change _ ∧ b<q ∧ c<q at hnames
      have hl := (hL b hnames.2.1 i k hik (by omega) (by omega)).mpr hb
      have hh := (hL c hnames.2.2 k j hkj hj (by omega)).mpr hc
      refine List.any_eq_true.mpr ⟨.binary a b c,hr,?_⟩
      simp only [beq_self_eq_true,Bool.true_and,List.any_eq_true,List.mem_range, Bool.and_eq_true,decide_eq_true_eq]
      exact ⟨k,by omega,⟨⟨hik,hkj⟩,hl⟩,hh⟩

theorem stage_correct (q n : Nat) (rs : List Rule) (F : List Bool)
    (hv : ∀ r∈rs,ValidRule q r) (hF : n≤F.length) (k : Nat) :
    ∀ a< q,∀ i j,i< j → j≤ n → j-i≤ k →
      (lookup (stage q n rs F k) a i j=true ↔ Derive rs a (slice F i j)) := by
  induction k with
  | zero => intro a ha i j hij hj hk; omega
  | succ k ih =>
    intro a ha i j hij hj hk
    rw [stage_lookup _ _ _ _ _ _ _ _ ha (by omega) hj]
    exact cell_value _ _ _ _ _ hv hF _ _ _ ha hij hj
      (fun b hb u v huv hvn hlen=>ih b hb u v huv hvn (by omega))

def cykMember (G F : List Bool) (n : Nat) : Bool :=
  match decodeGrammar G with
  | none => false
  | some (q,eps,rs) =>
    if F.length=n+1 && F[n]?.getD false then
      if n=0 then eps else lookup (stage q n rs F n) 0 0 n
    else false

theorem cykMember_correct (G F : List Bool) (n : Nat) :
    cykMember G F n=true ↔ ATG.GrammarCut.recognizes G F n := by
  unfold cykMember ATG.GrammarCut.recognizes
  cases hG : decodeGrammar G with
  | none => simp [hG]
  | some p =>
    obtain ⟨q,eps,rs⟩ := p
    have hv := ATG.GrammarLowerStandard.decodeGrammar_valid G q eps rs hG
    simp only [hG,Option.some.injEq,Prod.mk.injEq]
    by_cases hf : F.length=n+1 ∧ rawBit n F
    · have hlen : n≤F.length := by omega
      have hp : (decide (F.length=n+1) && F[n]?.getD false)=true := by
        simp only [Bool.and_eq_true,decide_eq_true_eq]
        exact hf
      rw [if_pos hp]
      by_cases hz : n=0
      · subst n
        simp only [if_pos rfl,hf,true_and, List.take_zero]
        constructor
        · intro h; exact ⟨q,eps,rs,⟨rfl,rfl,rfl⟩,Or.inl h⟩
        · rintro ⟨q',eps',rs',hE,h⟩
          obtain ⟨he1,he2,he3⟩ := hE
          subst q' eps' rs'
          rcases h with he|he
          · exact he
          · have := derive_positive he; simp at this
      · rw [if_neg hz,stage_correct q n rs F hv.2 hlen n 0 hv.1 0 n (by omega) (Nat.le_refl _) (by omega)]
        simp only [slice,hf,true_and,Nat.sub_zero,List.drop_zero]
        constructor
        · intro h; exact ⟨q,eps,rs,⟨rfl,rfl,rfl⟩,Or.inr h⟩
        · rintro ⟨q',eps',rs',hE,h⟩
          obtain ⟨he1,he2,he3⟩ := hE
          subst q' eps' rs'
          rcases h with ⟨he,_⟩|he
          · contradiction
          · exact he
    · have h' : ¬(decide (F.length=n+1) && F[n]?.getD false)=true := by
        simp [rawBit] at hf ⊢; exact hf
      rw [if_neg h']
      simp only [Bool.false_eq_true, false_iff]
      intro h
      exact hf ⟨h.1,h.2.1⟩

/-- Executable marked raw unary powers-of-two predicate. -/
def power2Raw (F : List Bool) (n : Nat) : Bool :=
  decide (F.length=n+1) && F[n]?.getD false &&
    decide (n=2^n.log2) &&
    (List.range n).all (fun i=>!(F[i]?.getD false))

theorem power2Raw_correct (F : List Bool) (n : Nat) :
    power2Raw F n=true ↔
      ATG.TwoSorted.Eval stdModel (fun _=>n) (fun _=>F) ATG.PowerGrammarHorizon.P2Raw := by
  rw [ATG.PowerGrammarHorizon.P2Raw_standard]
  simp only [power2Raw,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.mem_range,
    Bool.not_eq_true]
  constructor
  · rintro ⟨⟨⟨h1,h2⟩,h3⟩,h4⟩
    exact ⟨h1,h2,⟨n.log2,h3⟩,fun i hi=>by simpa [rawBit] using h4 i hi⟩
  · rintro ⟨h1,h2,⟨k,hk⟩,h3⟩
    refine ⟨⟨⟨h1,h2⟩,?_⟩,?_⟩
    · rw [hk,Nat.log2_two_pow]
    · intro i hi; simpa [rawBit] using h3 i hi

/-- The genuine two executable decisions agree exactly when the ordinary
grammar recognizes the marked word according to its actual derivation
semantics and the literal P2 target. -/
theorem decisions_agree (G F : List Bool) (n : Nat) :
    cykMember G F n=power2Raw F n ↔
      (ATG.GrammarCut.recognizes G F n ↔
        ATG.TwoSorted.Eval stdModel (fun _=>n) (fun _=>F) ATG.PowerGrammarHorizon.P2Raw) := by
  rw [← cykMember_correct,← power2Raw_correct]
  cases cykMember G F n <;> cases power2Raw F n <;> simp

#print axioms power2Raw_correct
#print axioms decisions_agree
#print axioms stage_length
#print axioms stage_lookup
#print axioms cell_value
#print axioms stage_correct
#print axioms cykMember_correct
end ATG.GrammarCYKAlgorithm
