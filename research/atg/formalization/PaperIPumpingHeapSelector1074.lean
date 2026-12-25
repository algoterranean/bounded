import PaperIPumpingHeapChildren1074
import PaperIPumpingModelParse1073

/-! Literal bounded numeric selector for each of the seven actual parse
heap fields. The represented exponent graph, not a newly assumed exponent
term, supplies all depth, height, and interval coordinates. -/
namespace ATG.PaperIPumpingHeapSelector1074
open ATG.TwoSorted ATG.TwoSorted.FullFormula ATG.GrammarParseFormula
open ATG.PaperIPumpingModelParse1073 ATG.PaperIPumpingHeapCoords1074
open ATGPaperIIIV0Arith ATGPaperIIIV0MoreArith ATGPaperIIIPureBitLength
open ATGPaperIIICNExponent ATG.MonotoneTV0 ATG.GuardedResourcePrograms
open ATGPaperIIICNBarePow
set_option maxHeartbeats 1500000
set_option maxRecDepth 10000

def FieldValue (M:Model)(ss:SEnv M)(J n row k v:M.Num)(C:Coord M ss J n (suc M row)):Prop :=
  (k=M.zero ∧ ((row=M.zero ∧ v=M.zero) ∨ (row≠M.zero ∧ v=suc M C.h))) ∨
  (k=M.one ∧ v=M.mul C.o C.b) ∨
  (k=nv M 2 ∧ v=M.mul (suc M C.o) C.b) ∨
  (k=nv M 3 ∧ ((row=M.zero ∧ v=M.zero) ∨ (row≠M.zero ∧
    (row=suc M (M.add v v) ∨ row=suc M (suc M (M.add v v)))))) ∨
  (k=nv M 4 ∧ ((C.b=M.one ∧ v=M.zero) ∨ (C.b≠M.one ∧ v=suc M (M.add row row)))) ∨
  (k=nv M 5 ∧ ((C.b=M.one ∧ v=M.zero) ∨ (C.b≠M.one ∧ v=suc M (suc M (M.add row row))))) ∨
  (k=nv M 6 ∧ ((C.b=M.one ∧ v=M.zero) ∨ (C.b≠M.one ∧ v=M.one)))

def chooseVal (row k v h b o:E):P :=
  or (and (eq k (lit 0)) (or (and (eq row (lit 0)) (eq v (lit 0)))
      (and (neg (eq row (lit 0))) (eq v (add h (lit 1))))))
  (or (and (eq k (lit 1)) (eq v (mul o b)))
  (or (and (eq k (lit 2)) (eq v (mul (add o (lit 1)) b)))
  (or (and (eq k (lit 3)) (or (and (eq row (lit 0)) (eq v (lit 0)))
    (and (neg (eq row (lit 0))) (or (eq row (add (add v v) (lit 1))) (eq row (add (add (add v v) (lit 1)) (lit 1))))) ))
  (or (and (eq k (lit 4)) (or (and (eq b (lit 1)) (eq v (lit 0)))
    (and (neg (eq b (lit 1))) (eq v (add (add row row) (lit 1))))))
  (or (and (eq k (lit 5)) (or (and (eq b (lit 1)) (eq v (lit 0)))
    (and (neg (eq b (lit 1))) (eq v (add (add (add row row) (lit 1)) (lit 1))))))
    (and (eq k (lit 6)) (or (and (eq b (lit 1)) (eq v (lit 0)))
    (and (neg (eq b (lit 1))) (eq v (lit 1))))))))))

def cap (M:Model)(J n N:M.Num):M.Num:=M.add (M.add (M.add J n) N) M.one

def CoordSmall (M:Model)(ss:SEnv M)(J n N q u:M.Num)(C:Coord M ss J n u):Prop :=
  M.le C.d (cap M q n N) ∧ M.le C.h (cap M q n N) ∧ M.le C.a (cap M q n N) ∧
  M.le C.b (cap M q n N) ∧ M.le C.o (cap M q n N)

def heapSelector : Formula :=
  let J:=free 1
  let n:=free 2
  let N:=free 3
  let c:=add (add (add (free 4) n) N) (lit 1)
  (ex N fun row=>ex (lit 6) fun k=>ex c fun v=>ex c fun d=>ex c fun h=>ex c fun a=>ex c fun b=>ex c fun o=>
    conj [lt row N,eq (free 0) (idxE row k v),GraphAt cnExp d a,GraphAt cnExp h b,eq (add d h) J,
      eq (mul a b) n,eq (add a o) (add row (lit 1)),lt o a,chooseVal row k v h b o]) 0

def FieldSem (M:Model)(ss:SEnv M)(J n N q row k v:M.Num):Prop:=
  ∃ C:Coord M ss J n (suc M row),CoordSmall M ss J n N q (suc M row) C ∧ FieldValue M ss J n row k v C

theorem heapSelector_eval (M:Model)(HV:Satisfies M V0.Axiom)(ns:NEnv M)(ss:SEnv M):
    Eval M ns ss heapSelector ↔
      ∃ row,M.le row (ns 3) ∧ ∃ k,M.le k (nv M 6) ∧
      ∃ v,M.le v (cap M (ns 4) (ns 2) (ns 3)) ∧
        strict M row (ns 3) ∧ ns 0=idxM M row k v ∧ FieldSem M ss (ns 1) (ns 2) (ns 3) (ns 4) row k v := by
  let A:=basic_facts M HV ss
  have h1:=nv_one A HV ss
  simp only [heapSelector,ex,conj,chooseVal,free,lit,add,mul,eq,lt,neg,
    GrammarParseFormula.and,GrammarParseFormula.or,idxE,pair,Eval,graphAt_eval,pairT_model,numVal_eq,
    evalTerm,push,h1,show nv M 0=M.zero from rfl,and_true,Nat.zero_add]
  unfold FieldSem CoordSmall FieldValue cap idxM strict suc
  constructor
  · rintro ⟨row,hr,k,hk,v,hv,d,hd,h,hh,a,ha,b,hb,o,ho,hrow,hcode,hdepth,hheight,hex,hprod,haddr,hoff,hval⟩
    refine ⟨row,hr,k,hk,v,hv,hrow,hcode,⟨d,h,a,b,o,hdepth,hheight,hex,hprod,haddr,hoff⟩,⟨hd,hh,ha,hb,ho⟩,hval⟩
  · rintro ⟨row,hr,k,hk,v,hv,hrow,hcode,C,hC,hval⟩
    exact ⟨row,hr,k,hk,v,hv,C.d,hC.1,C.h,hC.2.1,C.a,hC.2.2.1,C.b,hC.2.2.2.1,C.o,hC.2.2.2.2,
      hrow,hcode,C.depth,C.height,C.exponent,C.product,C.address,C.offset,hval⟩

#print axioms heapSelector_eval
end ATG.PaperIPumpingHeapSelector1074
