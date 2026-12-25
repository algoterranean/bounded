import PaperIVBalancedRank1079

/-! Exact finite global witness extension for the ACTUAL allocated
normalization tail (not a fresh copy of its semantics). Each comparator
uses the evaluation of the strict higher-bit suffix, its output feeds
the next block, and one resulting shared selector drives all muxes. -/
namespace ATG.PaperIVBalanced1080
open PaperIVBalanced1079 PaperIVBalanced1078 SparsePLSPoint

def suffixState {w : Nat} (a b : Fin w→Bool) (i : Nat) : Bool×Bool :=
  compareWord ((List.ofFn a).drop i) ((List.ofFn b).drop i)

theorem suffix_end {w : Nat} (a b : Fin w→Bool) (i : Nat) (h : w≤i) :
    suffixState a b i=(false,true) := by
  unfold suffixState
  rw [List.drop_eq_nil_of_le (by simpa using h),List.drop_eq_nil_of_le (by simpa using h)]
  rfl

theorem suffix_step {w : Nat} (a b : Fin w→Bool) (i : Fin w) :
    suffixState a b i.val=compareStep (a i) (b i) (suffixState a b (i.val+1)) := by
  unfold suffixState
  rw [List.drop_eq_getElem_cons (l:=List.ofFn a) (i:=i.val) (by simpa using i.isLt),
    List.drop_eq_getElem_cons (l:=List.ofFn b) (i:=i.val) (by simpa using i.isLt)]
  rw [List.getElem_ofFn,List.getElem_ofFn]
  rfl

def cmpValue (a b l e : Bool) : CompareAux→Bool
  | .notA=>!a
  | .eligible=>e && !a
  | .newLess=>e && !a && b
  | .xorLess=>addF l (e && !a && b)
  | .andLess=>mulF l (e && !a && b)
  | .less=>(compareStep a b (l,e)).1
  | .xorAB=>addF a b
  | .eqAB=>!(addF a b)
  | .equal=>(compareStep a b (l,e)).2

def muxValue (s a b : Bool) : MuxAux→Bool
  | .notSelect=>!s
  | .left=>s && a
  | .right=>!s && b
  | .out=>mux s a b

def allocatedVal {n k w : Nat} (v : Wire n k→Bool) (candidate : Fin n→Wire n k)
    (a b : Fin w→Wire n k) : AllocWire n k w→Bool
  | .inl q=>v q
  | .inr (.inl bit)=>bit
  | .inr (.inr (.inl (i,q)))=>let old:=suffixState (v∘a) (v∘b) (i.val+1)
    cmpValue (v (a i)) (v (b i)) old.1 old.2 q
  | .inr (.inr (.inr (i,q)))=>muxValue (suffixState (v∘a) (v∘b) 0).1 (v (candidate i)) (v (input i)) q

def blockAt {n k w : Nat} (a b : Fin w→Wire n k) (i : Fin w) : CompareBlock (AllocWire n k w) :=
  { a:=.inl (a i), b:=.inl (b i), notA:=cmp i .notA, eligible:=cmp i .eligible,
    newLess:=cmp i .newLess,xorLess:=cmp i .xorLess,andLess:=cmp i .andLess,
    less:=cmp i .less,xorAB:=cmp i .xorAB,eqAB:=cmp i .eqAB,equal:=cmp i .equal }

theorem compareBlocks_def {n k w : Nat} (a b : Fin w→Wire n k) :
    compareBlocks a b=List.ofFn (blockAt a b) := rfl

theorem cmp_out {n k w : Nat} (v : Wire n k→Bool) (candidate : Fin n→Wire n k)
    (a b : Fin w→Wire n k) (i : Nat) :
    let x:=allocatedVal v candidate a b
    let p:=compareOut auxInit ((compareBlocks a b).drop i)
    (x p.1,x p.2)=suffixState (v∘a) (v∘b) i := by
  dsimp
  rw [compareBlocks_def]
  by_cases hi : i<w
  · rw [List.drop_eq_getElem_cons (by simpa using hi),List.getElem_ofFn]
    let j : Fin w := ⟨i,hi⟩
    change compareStep (v (a j)) (v (b j))
      (suffixState (v∘a) (v∘b) (i+1))=suffixState (v∘a) (v∘b) i
    exact (suffix_step (v∘a) (v∘b) j).symm
  · rw [List.drop_eq_nil_of_le (by simp; omega),suffix_end _ _ _ (by omega)]
    rfl

theorem cmp_block_sat {n k w : Nat} (v : Wire n k→Bool)
    (candidate : Fin n→Wire n k) (a b : Fin w→Wire n k) (i : Fin w) (ht : v chart=true) :
    let x:=allocatedVal v candidate a b
    let p:=compareOut auxInit ((compareBlocks a b).drop (i.val+1))
    satisfiesRows x (compareBlockRows (.inl chart) p.1 p.2 (blockAt a b i)) := by
  dsimp
  let x:=allocatedVal v candidate a b
  let p:=compareOut auxInit ((compareBlocks a b).drop (i.val+1))
  have hp:=cmp_out v candidate a b (i.val+1)
  have hl : x p.1=(suffixState (v∘a) (v∘b) (i.val+1)).1:=congrArg Prod.fst hp
  have he : x p.2=(suffixState (v∘a) (v∘b) (i.val+1)).2:=congrArg Prod.snd hp
  change satisfiesRows x (compareBlockRows (.inl chart) p.1 p.2 (blockAt a b i))
  intro g hg
  simp [compareBlockRows,blockAt] at hg
  rcases hg with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [gateCondition,hl,he]
  all_goals simp [x,allocatedVal,PaperIVBalanced1079.cmp,cmpValue,ht,PaperIVBalanced1078.xor_true,mulF,compareStep]
  all_goals
    cases v (a i) <;> cases v (b i) <;>
      cases (suffixState (v∘a) (v∘b) (i.val+1)).1 <;>
      cases (suffixState (v∘a) (v∘b) (i.val+1)).2 <;> rfl

theorem compare_tail_sat {n k w : Nat} (v : Wire n k→Bool)
    (candidate : Fin n→Wire n k) (a b : Fin w→Wire n k) (ht : v chart=true) :
    satisfiesRows (allocatedVal v candidate a b)
      (compareRows (.inl chart) auxInit (compareBlocks a b)) := by
  let x:=allocatedVal v candidate a b
  have hs (i : Nat) (hi : i≤w) :
      satisfiesRows x (compareRows (.inl chart) auxInit ((compareBlocks a b).drop i)) := by
    apply Nat.decreasingInduction (n:=w) (motive:=fun i _=>
      satisfiesRows x (compareRows (.inl chart) auxInit ((compareBlocks a b).drop i))) ?_ ?_ hi
    · intro j hj ih
      have hh : j<(compareBlocks a b).length := by simpa [compareBlocks] using hj
      rw [List.drop_eq_getElem_cons hh]
      have hblock : (compareBlocks a b)[j]=(blockAt a b (⟨j,hj⟩ : Fin w)) := by
        simp [compareBlocks_def,List.getElem_ofFn]
      rw [hblock]
      intro g hg
      rcases List.mem_append.mp hg with h|h
      · exact ih g h
      · exact cmp_block_sat v candidate a b ⟨j,hj⟩ ht g h
    · rw [List.drop_eq_nil_of_le (by simp [compareBlocks])]
      intro g hg
      simp [compareRows] at hg
      rcases hg with rfl|rfl <;> simp [gateCondition,x,allocatedVal,auxInit,ht]
  simpa using hs 0 (by omega)

theorem mux_block_sat {n k w : Nat} (v : Wire n k→Bool) (candidate : Fin n→Wire n k)
    (a b : Fin w→Wire n k) (i : Fin n) (ht : v chart=true) :
    satisfiesRows (allocatedVal v candidate a b) (muxBlockRows (.inl chart) (muxBlocks candidate a b i)) := by
  let x:=allocatedVal v candidate a b
  have hp:=cmp_out v candidate a b 0
  simp only [List.drop_zero] at hp
  have hsel : x (compareOut auxInit (compareBlocks a b)).1=(suffixState (v∘a) (v∘b) 0).1:=congrArg Prod.fst hp
  change satisfiesRows x (muxBlockRows (.inl chart) (muxBlocks candidate a b i))
  intro g hg
  simp [muxBlockRows,muxBlocks] at hg
  rcases hg with rfl|rfl|rfl|rfl
  all_goals simp only [gateCondition,hsel]
  all_goals simp [x,allocatedVal,mx,muxValue,ht,PaperIVBalanced1078.xor_true,mulF,mux]
  all_goals
    cases (suffixState (v∘a) (v∘b) 0).1 <;> cases v (candidate i) <;> cases v (input i) <;> rfl

theorem mux_out {n k w : Nat} (v : Wire n k→Bool) (candidate : Fin n→Wire n k)
    (a b : Fin w→Wire n k) (i : Fin n) :
    allocatedVal v candidate a b (muxBlocks candidate a b i).out =
      mux (suffixState (v∘a) (v∘b) 0).1 (v (candidate i)) (v (input i)) := rfl

theorem allocated_extension {n k w : Nat} (G : Program n k) (candidate : Fin n→Wire n k)
    (a b : Fin w→Wire n k) (s : Fin n→Bool)
    (hopt : unsignedValue (costWord G b s)≤unsignedValue (costWord G a s)) :
    let v:=valuation G true s
    let x:=allocatedVal v candidate a b
    satisfiesRows x (allocatedRows G candidate a b) ∧ (∃ q,x q=true) ∧ ∀ j,x (.inl (input j))=s j := by
  let v:=valuation G true s
  let x:=allocatedVal v candidate a b
  have ht : v chart=true := rfl
  have hcmp : satisfiesRows x (compareRows (.inl chart) auxInit (compareBlocks a b)) :=
    compare_tail_sat v candidate a b ht
  have hbase := valuation_satisfies G true s (fun _=>Or.inl rfl)
  have hless : (suffixState (v∘a) (v∘b) 0).1=false := by
    unfold suffixState
    rw [List.drop_zero,List.drop_zero,compare_exact _ _ (by simp)]
    change decide (unsignedValue (costWord G a s)<unsignedValue (costWord G b s))=false
    exact decide_eq_false (by omega)
  refine ⟨?_,⟨.inl chart,rfl⟩,fun _=>rfl⟩
  intro g hg
  rcases List.mem_append.mp hg with hg|hg
  · obtain ⟨r,hr,rfl⟩:=List.mem_map.mp hg
    exact (mapEquation_exact Sum.inl x r).mpr (hbase r hr)
  · rcases List.mem_append.mp hg with hg|hg
    · exact hcmp g hg
    · obtain ⟨B,hB,hg⟩:=List.mem_flatMap.mp hg
      obtain ⟨i,rfl⟩:=List.mem_ofFn.mp hB
      rcases List.mem_append.mp hg with hg|hg
      · exact mux_block_sat v candidate a b i ht g hg
      · have he : g=.fixed (muxBlocks candidate a b i).out (muxBlocks candidate a b i).b := by simpa using hg
        subst g
        change x (muxBlocks candidate a b i).out=x (muxBlocks candidate a b i).b
        change allocatedVal v candidate a b (muxBlocks candidate a b i).out=v (input i)
        rw [mux_out,hless,mux_exact]
        rfl

end ATG.PaperIVBalanced1080
