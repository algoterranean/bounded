import FormedNonRes
namespace D2578
open ATG.BinaryPVCut ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms ATG.BinaryPVGrammarBits
open ATG.BinaryPVNamedPower ATG.BinaryPVCompare ATG.BinaryPVIteration ATG.BinaryPVSelect
open D2554.Formed
noncomputable section
open Classical
set_option maxHeartbeats 3000000

def literalOKT {n:Nat}(N j:Term n):Term n:=
  mul (leT two j) (leT (succ j) (mul two (succ N)))
theorem literalOKT_exact {n:Nat}(N j:Term n)(e:Args n):
  evalTerm (literalOKT N j) e=if literalOK (evalTerm N e) (evalTerm j e) then 1 else 0 :=by
  change evalCode leCode (fun k=>evalTerm (![two,j] k) e) *
    evalCode leCode (fun k=>evalTerm (![succ j,mul two (succ N)] k) e)=_
  rw [eval_vec2,eval_vec2,le_exact,le_exact]
  change (if 2≤evalTerm j e then 1 else 0)*
    (if evalTerm j e+1≤2*(evalTerm N e+1) then 1 else 0)=_
  unfold literalOK
  by_cases h:2≤evalTerm j e <;> by_cases h':evalTerm j e+1≤2*(evalTerm N e+1) <;>
    simp [h,h'] <;> omega

def extZ : Term 8:=mul two (.var 1)
def extC : Term 8:=.app tripleCode ![.var 4,extZ,.var 2,.var 2,.var 7]
def extD : Term 8:=.app tripleCode ![.var 5,extZ,.var 3,.var 3,.var 7]
def extE : Term 8:=.app tripleCode ![.var 6,succ extZ,D2562.oppositeT (.var 2),
  D2562.oppositeT (.var 3),.var 7]
def extCode : Code 8:=.compose
  (mul (eqT (.var 1) (succ (.var 0)))
    (mul (literalOKT (.var 0) (.var 2))
      (mul (literalOKT (.var 0) (.var 3))
        (mul extC (mul extD extE)))))

theorem app5_exact {n:Nat}(a b c d e:Term n)(v:Args n):
  (fun k=>evalTerm (![a,b,c,d,e] k) v)=![evalTerm a v,evalTerm b v,evalTerm c v,evalTerm d v,evalTerm e v]:=by
  funext k
  cases k using Fin.cases with
  | zero=>rfl
  | succ k=>cases k using Fin.cases with
    | zero=>rfl
    | succ k=>cases k using Fin.cases with
      | zero=>rfl
      | succ k=>cases k using Fin.cases with
        | zero=>rfl
        | succ k=>rw [Fin.eq_zero k];rfl

theorem formed_bit_test (a j:Nat):D2562.bitAt a j=1 ↔ a.testBit j=true:=by
  rw [Nat.testBit_eq_decide_div_mod_eq,decide_eq_true_eq]
  rfl

-- Exact actual formed verifier for one native definition and its three
-- inserted clause masks. The size |s| is a paid width, not a compact
-- binary upper-index promise. No assertion of freshness after arbitrarily
-- relocating previously allocated extension names.
theorem extCode_exact (n z a b C D E s:Nat)
    (hz:2*z+1<s.size)(ha:a<s.size)(hb:b<s.size)
    (hoa:D2562.opposite a<s.size)(hob:D2562.opposite b<s.size):
    evalCode extCode ![n,z,a,b,C,D,E,s]=1 ↔ exactExtension n z a b C D E :=by
  let v:Args 8:=![n,z,a,b,C,D,E,s]
  have ec:evalTerm extC v=evalCode tripleCode ![C,2*z,a,a,s]:=by
    unfold extC
    change evalCode tripleCode (fun k=>evalTerm (![.var 4,extZ,.var 2,.var 2,.var 7] k) v)=_
    rw [app5_exact];rfl
  have ed:evalTerm extD v=evalCode tripleCode ![D,2*z,b,b,s]:=by
    unfold extD
    change evalCode tripleCode (fun k=>evalTerm (![.var 5,extZ,.var 3,.var 3,.var 7] k) v)=_
    rw [app5_exact];rfl
  have ee:evalTerm extE v=evalCode tripleCode ![E,2*z+1,D2562.opposite a,D2562.opposite b,s]:=by
    unfold extE
    change evalCode tripleCode (fun k=>evalTerm (![.var 6,succ extZ,D2562.oppositeT (.var 2),D2562.oppositeT (.var 3),.var 7] k) v)=_
    rw [app5_exact,D2562.oppositeT_exact,D2562.oppositeT_exact];rfl
  have hL:evalCode leCode ![0,0]=1:=by rw [le_exact];rfl
  change evalTerm (eqT (.var 1) (succ (.var 0))) v *
    (evalTerm (literalOKT (.var 0) (.var 2)) v*
      (evalTerm (literalOKT (.var 0) (.var 3)) v*
        (evalTerm extC v*(evalTerm extD v*evalTerm extE v))))=1 ↔ _
  rw [eqT_eval,literalOKT_exact,literalOKT_exact,ec,ed,ee]
  change (if z=n+1 then 1 else 0)*
    ((if literalOK n a then 1 else 0)*((if literalOK n b then 1 else 0)*
      (evalCode tripleCode ![C,2*z,a,a,s]*
        (evalCode tripleCode ![D,2*z,b,b,s]*evalCode tripleCode ![E,2*z+1,D2562.opposite a,D2562.opposite b,s]))))=1 ↔ _
  have mulone (u v:Nat):u*v=1 ↔ u=1 ∧ v=1:=by
    constructor
    · intro h
      have hu:u≤1:=by
        by_contra h0
        have hv:1≤v:=by
          by_contra h1
          have hv:v=0:=by omega
          simp [hv] at h
        have hk:u*1≤u*v:=Nat.mul_le_mul_left _ hv
        simp at hk
        omega
      have hv:v≤1:=by
        by_contra h0
        have hu:1≤u:=by
          by_contra h1
          have hh:u=0:=by omega
          simp [hh] at h
        have hk:1*v≤u*v:=Nat.mul_le_mul_right _ hu
        simp at hk
        omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hu with h0|h0 <;>
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hv with h1|h1 <;> simp_all
    · rintro ⟨rfl,rfl⟩;rfl
  simp only [mulone]
  rw [tripleCode_exact _ _ _ _ _ (by omega) ha ha,
      tripleCode_exact _ _ _ _ _ (by omega) hb hb,
      tripleCode_exact _ _ _ _ _ hz hoa hob]
  simp only [ite_eq_left_iff,zero_ne_one,imp_false,not_not]
  simp only [exactExtension,formed_bit_test,or_self,D2562.opposite,D2570.opposite]

/-- Direct external equivalences to the ACTUAL native semantic clauses,
    not a new axiomatized weakening/tautology/extension relation. -/
theorem formed_weakening (n:Nat)(A C:NativeERSound2537.Clause):
  evalCode weakCode ![D2570.clauseMask A,D2570.clauseMask C]=1 ∧
    evalCode rangeCode ![D2570.clauseMask C,n]=1 ↔
    NativeERSound2537.subset A C=true ∧ NativeERSound2537.bounded n C=true :=by
  rw [weakCode_exact,rangeCode_exact,D2570.mask_subset,bounded_mask_iff]
  simp only [formed_bit_test]

theorem formed_tautology (n:Nat)(C:NativeERSound2537.Clause):
  evalCode tautCode (fun _=>D2570.clauseMask C)=1 ∧
    evalCode rangeCode ![D2570.clauseMask C,n]=1 ↔
    C.any (fun p=>C.contains (NativeERSound2537.flip p))=true ∧
      NativeERSound2537.bounded n C=true :=by
  rw [tautCode_exact,rangeCode_exact,D2570.mask_taut,bounded_mask_iff]
  simp only [formed_bit_test,D2562.opposite,D2570.opposite]

theorem formed_extension (n z s:Nat)(db:List NativeERSound2537.Clause)
    (a b:NativeERSound2537.Lit)
    (hz:2*z+1<s.size)(ha:D2570.index a<s.size)(hb:D2570.index b<s.size)
    (hoa:D2562.opposite (D2570.index a)<s.size)(hob:D2562.opposite (D2570.index b)<s.size):
  evalCode extCode ![n,z,D2570.index a,D2570.index b,
    D2570.clauseMask [(z,false),a],D2570.clauseMask [(z,false),b],
    D2570.clauseMask [(z,true),NativeERSound2537.flip a,NativeERSound2537.flip b],s]=1 ↔
    NativeERSound2537.step (n,db) (.extension z a b)=some (z,db++extClauses z a b) :=by
  rw [extCode_exact _ _ _ _ _ _ _ _ hz ha hb hoa hob,native_extension_exact]

#print axioms formed_weakening
#print axioms formed_tautology
#print axioms formed_extension
#print axioms literalOKT_exact
#print axioms extCode_exact
end
end D2578
