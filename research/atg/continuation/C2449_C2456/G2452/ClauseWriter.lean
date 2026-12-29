import FormedLiteral2445
import LocalTableau2445
namespace G2452
open ATG.PaperII ATG.PaperII.LocalTruthTable2445 ATG.PaperII.LocalTableau2445
open ATG.PaperII.FormedLiteral2445 ATG.PaperII.FormedConcat2445
open ATG.C2438 ATG.C2430 ATG.BinaryPVFormation ATG.BinaryPVBaseAxioms
open ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVSelect
open G2436
noncomputable section

def encodeClauses (f : CNF) : Word := (f.map encodeClause).flatten

theorem encodeClauses_append (f g : CNF) :
 encodeClauses (f++g)=encodeClauses f++encodeClauses g := by simp [encodeClauses]

/-- Fixed finite list of clause schemas, each with actual formed address
and sign terms. The only dynamic arities are field and time loops. -/
def clausesTerm {n} (cap : Term n) : List (List (Term n × Term n)) → Term n
 | [] => constWord []
 | c::cs => appendT (clauseTerm cap c) (clausesTerm cap cs)

theorem clausesTerm_exact {n} (cap : Term n) (cs : List (List (Term n × Term n)))
 (x : Args n) (h : ∀ c∈cs,∀ l∈c,evalTerm l.1 x+1≤(evalTerm cap x).size) :
 evalTerm (clausesTerm cap cs) x=markNum (encodeClauses (cs.map (fun c=>c.map (evalLiteral x)))) := by
 induction cs with
 | nil=>rfl
 | cons c cs ih=>
   have hc:=clauseTerm_exact cap c x (h c (by simp))
   have ht:=ih (fun f hf=>h f (List.mem_cons_of_mem _ hf))
   exact appendT_exact _ _ x _ _ hc ht

def boolTerm {n} (b : Bool) : Term n := numTerm b.toNat

theorem boolTerm_exact {n} (b : Bool) (x : Args n) :
 evalTerm (boolTerm b) x=b.toNat := numTerm_exact _ _

theorem boolTerm_sign {n} (b : Bool) (x : Args n) :
 decide (evalTerm (boolTerm b) x≠0)=b := by rw [boolTerm_exact];cases b<;>rfl

/-- All truth-table masks have fixed finite arity k. Enumerate them at
formation time exactly in the archived order; no runtime exponential
search in the input size. -/
def ruleTemplates {n k} (out : Term n) (port : Fin k→Term n)
 (g : (Fin k→Bool)→Term n) : List (List (Term n × Term n)) :=
 (masks k).map (fun v=>(out,g v)::List.ofFn (fun j=>(port j,boolTerm (!(v j)))))

theorem ruleTemplates_eval {n k N} (out : Term n) (port : Fin k→Term n)
 (g : (Fin k→Bool)→Term n) (x : Args n)
 (o : Fin N) (p : Fin k→Fin N) (f : (Fin k→Bool)→Bool)
 (ho : evalTerm out x=o.val) (hp : ∀ j,evalTerm (port j) x=(p j).val)
 (hg : ∀ v,decide (evalTerm (g v) x≠0)=f v) :
 (ruleTemplates out port g).map (fun c=>c.map (evalLiteral x))=ruleCNF o p f := by
 simp only [ruleTemplates,ruleCNF,List.map_map]
 congr 1
 funext v
 simp only [Function.comp_apply,List.map_cons,ruleClause,evalLiteral,ho,hg,List.map_ofFn]
 congr 1
 congr 1
 funext j
 change (⟨evalTerm (port j) x,decide (evalTerm (boolTerm (!(v j))) x≠0)⟩ : Literal)= _
 rw [hp,boolTerm_sign]

theorem ruleWriter_exact {n k N} (cap out : Term n) (port : Fin k→Term n)
 (g : (Fin k→Bool)→Term n) (x : Args n)
 (o : Fin N) (p : Fin k→Fin N) (f : (Fin k→Bool)→Bool)
 (ho : evalTerm out x=o.val) (hp : ∀ j,evalTerm (port j) x=(p j).val)
 (hg : ∀ v,decide (evalTerm (g v) x≠0)=f v) (hcap : N≤(evalTerm cap x).size) :
 evalTerm (clausesTerm cap (ruleTemplates out port g)) x=markNum (encodeClauses (ruleCNF o p f)) := by
 rw [clausesTerm_exact]
 · rw [ruleTemplates_eval out port g x o p f ho hp hg]
 · intro c hc l hl
   obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc
   rcases List.mem_cons.mp hl with h|h
   · rw [h,ho]
     exact o.isLt.trans_le hcap
   · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
     rw [hp]
     exact (p j).isLt.trans_le hcap

/-- Actual unary stroke literal length bound. -/
theorem encodeLiteral_len (l : Literal) :
 (encodeLiteral l).length=6+3*(l.zeroBasedName+1) := by
 unfold encodeLiteral
 cases l.positive <;> simp [tokenPos,tokenNeg,tokenStroke,tokenEnd,List.length_flatten,List.map_replicate,Nat.mul_comm] <;>omega

theorem encodedClause_bound (N : Nat) (c : List Literal)
 (h : ∀ l∈c,l.zeroBasedName<N) :
 (encodeClause c).length≤6+c.length*(6+3*N) := by
 have hh : ((c.map encodeLiteral).flatten).length≤c.length*(6+3*N) := by
   induction c with
   | nil=>simp
   | cons l c ih=>
     simp only [List.map_cons,List.flatten_cons,List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul]
     have hl:=encodeLiteral_len l
     have h1:=h l (by simp)
     have h2:=ih (fun a ha=>h a (List.mem_cons_of_mem _ ha))
     omega
 unfold encodeClause
 rw [List.length_append,List.length_append]
 change 3+((c.map encodeLiteral).flatten).length+3≤_
 omega

theorem ruleWriter_bound {k N} (o : Fin N) (p : Fin k→Fin N)
 (f : (Fin k→Bool)→Bool) :
 (encodeClauses (ruleCNF o p f)).length≤2^k*(6+(k+1)*(6+3*N)) := by
 have h1:=ruleCNF_size o p f
 have h2 : ∀ c∈ruleCNF o p f,(encodeClause c).length≤6+(k+1)*(6+3*N) := by
   intro c hc
   have hcl := h1.2 c hc
   rw [←hcl]
   apply encodedClause_bound
   intro l hl
   obtain ⟨v,hv,rfl⟩:=List.mem_map.mp hc
   rcases List.mem_cons.mp hl with h|h
   · rw [h];exact o.isLt
   · obtain ⟨j,rfl⟩:=List.mem_ofFn.mp h
     exact (p j).isLt
 have hall : ∀ cs : CNF,(∀ c∈cs,(encodeClause c).length≤6+(k+1)*(6+3*N)) →
     (encodeClauses cs).length≤cs.length*(6+(k+1)*(6+3*N)) := by
   intro cs hc
   induction cs with
   | nil=>simp [encodeClauses]
   | cons c cs ih=>
     change (encodeClause c++encodeClauses cs).length≤_
     rw [List.length_append,List.length_cons,Nat.add_mul,Nat.one_mul,Nat.add_comm (cs.length*(6+(k+1)*(6+3*N))) _]
     exact Nat.add_le_add (hc c (by simp)) (ih (fun l hl=>hc l (List.mem_cons_of_mem _ hl)))
 have h:=hall _ h2
 rwa [h1.1] at h

/-- A rowStream indexed by actual finite field/time ranges is exactly the
archived List.ofFn flattening. -/
theorem rowStream_ofFn (R : Nat→Word) (i : Nat) :
 rowStream R i=(List.ofFn (fun j:Fin i=>R j.val)).flatten := by
 induction i with
 | zero=>rfl
 | succ i ih=>
   rw [rowStream,ih,List.ofFn_succ']
   simp [List.concat_eq_append,List.flatten_append]

#print axioms clausesTerm_exact
#print axioms ruleTemplates_eval
#print axioms ruleWriter_exact
#print axioms ruleWriter_bound
#print axioms rowStream_ofFn
end
end G2452
