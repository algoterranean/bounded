import MatrixTrue3534

namespace G3510
open G3446 G3494 ATG.BinaryPVFOL ATG.BinaryPVFormation ATG.BinaryPVOpenInduction
open ATG.BinaryPVBaseAxioms ATG.BinaryPVProof ATG.BinaryPVBoundedInduction
open ATG.TwoSorted ATG.BinaryPVLiteralGrammar
open ATG.PaperII.BinarySharpSAT1071
noncomputable section
set_option maxHeartbeats 4000000

-- Exact syntactic recursion, not an unverified all-FP function alias.
-- It compiles an old formula to the actual finite typed sharp syntax.
def normalizeCode : {n:Nat}→Map n→Map n→Term n→Formula→ATG.BinaryPVSharpSearch1071.Sharp n
 | _,_,_,_,.falsum=>.openF .falsum
 | _,_,_,_,.truth=>.not (.openF .falsum)
 | _,a,b,_,.eq t u=>.openF (.eq (numTerm a b t) (numTerm a b u))
 | _,a,b,_,.strEq i j=>.openF (.eq (b i) (b j))
 | _,a,b,_,.le t u=>.openF (.le (numTerm a b t) (numTerm a b u))
 | _,a,b,_,.bit t j=>.openF (.eq (bitTerm (b j) (numTerm a b t)) one)
 | _,a,b,c,.not p=>.not (normalizeCode a b c p)
 | _,a,b,c,.and p q=>.and (normalizeCode a b c p) (normalizeCode a b c q)
 | _,a,b,c,.or p q=>.or (normalizeCode a b c p) (normalizeCode a b c q)
 | _,a,b,c,.implies p q=>.imp (normalizeCode a b c p) (normalizeCode a b c q)
 | _,a,b,c,.allLE t p=>.allLen c
    (.imp (.openF (.le (.var 0) (weaken (numTerm a b t)))) (normalizeCode (bindMap a) (liftMap b) (weaken c) p))
 | _,a,b,c,.someLE t p=>.someLen c
    (.and (.openF (.le (.var 0) (weaken (numTerm a b t)))) (normalizeCode (bindMap a) (liftMap b) (weaken c) p))

theorem normalizeCode_exact (p:Formula):∀{n:Nat}(a b:Map n)(c:Term n),
    ATG.BinaryPVSharpSearch1071.sharpB (normalizeCode a b c p)=G3446.normalize a b c p:=by
  induction p with
  | falsum | truth | eq | strEq | le | bit=>intros;rfl
  | not p hp=>intros;simp only [normalizeCode,ATG.BinaryPVSharpSearch1071.sharpB,G3446.normalize,hp]
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intros
    simp only [normalizeCode,ATG.BinaryPVSharpSearch1071.sharpB,G3446.normalize,hp,hq]
  | allLE t p hp | someLE t p hp=>
    intros
    simp only [normalizeCode,ATG.BinaryPVSharpSearch1071.sharpB,G3446.normalize,hp]

def simpleMap {n:Nat}(a:Map n):Prop:=∀i,a i=z∨∃j,a i=.var j

theorem simpleLift {n:Nat}{a:Map n}(h:simpleMap a):simpleMap (liftMap a):=by
  intro i
  rcases h i with he|⟨j,he⟩
  · left;change weaken (a i)=z;rw [he]
    first | rfl | (change Term.app .zero _=Term.app .zero _; congr 1; funext j; exact Fin.elim0 j)
  · right;refine ⟨j.succ,?_⟩;change weaken (a i)=.var j.succ;rw [he];rfl

theorem simpleBind {n:Nat}{a:Map n}(h:simpleMap a):simpleMap (bindMap a):=by
  intro i;cases i with
  | zero=>exact Or.inr ⟨0,rfl⟩
  | succ i=>exact simpleLift h i

def argsCarrier (n:Nat):Term n:=listCarrier (List.ofFn fun j:Fin n=>Term.var j)
def normTester {n:Nat}(a b:Map n)(p:Formula):OpenFormula n:=
  OTest (normalizeCode (fun i=>len (a i)) b (budgetCarrier p (argsCarrier n)) p)

theorem simpleDom {P:Structure}(HU:UOpen P)(H:SmallFacts P){n:Nat}(x:Env P n)
    (a:Map n)(h:simpleMap a)(i:Nat):
    (lenModel P H).le ((lenBridge P H).num (value P (a i) x))
      ((lenBridge P H).num (value P (argsCarrier n) x)):=by
  rcases h i with he|⟨j,he⟩
  · rw [he,canonical_map_zero HU H x];exact (UOpen_order HU H).zero _
  · rw [he]
    apply listCarrier_dom (lenBridge P H) (UOpen_order HU H) (UOpen_carriers HU H)
    exact List.mem_ofFn.mpr ⟨j,rfl⟩

theorem normTester_exact {P:Structure}(HU:UOpen P)(H:SmallFacts P){n:Nat}(x:Env P n)
    (a b:Map n)(ha:simpleMap a)(hb:simpleMap b)(p:Formula):
    Holds P x (embedOpen (normTester a b p))↔Holds P x (compileBound a b p):=by
  have hn:=literalSharp_exact (lenBridge P H) (UOpen_order HU H) (UOpen_carriers HU H)
    (numeric_down P H) x a b (argsCarrier n) p
    (fun i=>simpleDom HU H x a ha i)
    (fun i=>by rw [sEnv,←(lenBridge P H).len_str];exact simpleDom HU H x b hb i)
  let q:=normalizeCode (fun i=>len (a i)) b (budgetCarrier p (argsCarrier n)) p
  change TestTruth P x q↔Holds P x (compileBound a b p)
  have he:=sharp_test_model HU q x
  rw [he]
  change Holds P x (bEmbed (ATG.BinaryPVSharpSearch1071.sharpB (normalizeCode (fun i=>len (a i)) b (budgetCarrier p (argsCarrier n)) p)))↔_
  rw [normalizeCode_exact]
  exact hn.symm

-- Only the old bounded nodes are replaced; every original unbounded
-- number/string quantifier and connective remains in identical order.
def compileNorm {n:Nat}(a b:Map n):FullFormula→Form n
  | .bounded p=>embedOpen (normTester a b p)
  | .falsum=>.falsum
  | .truth=>truth
  | .not p=>.not (compileNorm a b p)
  | .and p q=>.and (compileNorm a b p) (compileNorm a b q)
  | .or p q=>.or (compileNorm a b p) (compileNorm a b q)
  | .implies p q=>.imp (compileNorm a b p) (compileNorm a b q)
  | .allN p=>.all (compileNorm (bindMap a) (liftMap b) p)
  | .someN p=>.some (compileNorm (bindMap a) (liftMap b) p)
  | .allS p=>.all (compileNorm (liftMap a) (bindMap b) p)
  | .someS p=>.some (compileNorm (liftMap a) (bindMap b) p)

theorem compileNorm_exact {P:Structure}(HU:UOpen P)(H:SmallFacts P)(p:FullFormula):
    ∀{n:Nat}(x:Env P n)(a b:Map n),simpleMap a→simpleMap b→
      (Holds P x (compileNorm a b p)↔Holds P x (compile a b p)):=by
  induction p with
  | bounded p=>intro n x a b ha hb;exact normTester_exact HU H x a b ha hb p
  | falsum | truth=>intros;rfl
  | not p hp=>intro n x a b ha hb;simp only [compileNorm,compile,Holds,hp x a b ha hb]
  | and p q hp hq | or p q hp hq | implies p q hp hq=>
    intro n x a b ha hb;simp only [compileNorm,compile,Holds,hp x a b ha hb,hq x a b ha hb]
  | allN p hp=>intro n x a b ha hb;exact forall_congr' (fun y=>hp (extend y x) _ _ (simpleBind ha) (simpleLift hb))
  | someN p hp=>intro n x a b ha hb;exact exists_congr (fun y=>hp (extend y x) _ _ (simpleBind ha) (simpleLift hb))
  | allS p hp=>intro n x a b ha hb;exact forall_congr' (fun y=>hp (extend y x) _ _ (simpleLift ha) (simpleBind hb))
  | someS p hp=>intro n x a b ha hb;exact exists_congr (fun y=>hp (extend y x) _ _ (simpleLift ha) (simpleBind hb))

def closedNorm (p:FullFormula):Form 0:=compileNorm (fun _=>z) (fun _=>z) p
theorem closedNorm_exact {P:Structure}(HU:UOpen P)(p:FullFormula):
    Holds P Fin.elim0 (closedNorm p)↔Holds P Fin.elim0 (closed p):=
  compileNorm_exact HU (UOpen_smallFacts HU) p Fin.elim0 _ _ (fun _=>Or.inl rfl) (fun _=>Or.inl rfl)

def NormalizedMatrixD:Form 0:=closedNorm MatrixD
theorem normalized_matrix_D_equiv {P:Structure}(HU:UOpen P):
    Holds P Fin.elim0 NormalizedMatrixD↔Holds P Fin.elim0 BinaryTDec:=
  (closedNorm_exact HU MatrixD).trans (true_open_matrix_equiv HU)

#print axioms normalizeCode_exact
#print axioms normTester_exact
#print axioms compileNorm_exact
#print axioms closedNorm_exact
#print axioms normalized_matrix_D_equiv
end
end G3510
