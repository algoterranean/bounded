import PaperIVVerifierExpr1088

namespace ATG.PaperIVVerifier1088
open PNP.TM

theorem transition_expr_length {n B:Nat} (tm:TM n) (act:Transition n→Expr (Field n B)) :
    (transitionExpr tm act).length=4*n := by
  simp [transitionExpr,alphabet,List.length_flatMap,Nat.mul_comm]

theorem transition_expr_size {n B:Nat} (tm:TM n) (act:Transition n→Expr (Field n B))
    (h:∀ tr,(act tr).size≤5) :
    ∀ e∈transitionExpr tm act,e.size≤9 := by
  intro e he
  obtain ⟨q,hq,he⟩:=List.mem_flatMap.mp he
  obtain ⟨s,hs,rfl⟩:=List.mem_map.mp he
  have hh:=h (tm.transition q s)
  simp [Expr.size]
  omega

theorem dispatch_expr_size {n B:Nat} (tm:TM n) (f:Field n B) (act:Transition n→Expr (Field n B))
    (h:∀ tr,(act tr).size≤5) : (dispatchExpr tm f act).size≤12+40*n := by
  have hh:=disjoin_size (transitionExpr tm act) 9 (transition_expr_size tm act h)
  rw [transition_expr_length] at hh
  simp [dispatchExpr,haltExpr,Expr.size]
  omega

theorem front_expr_size {n B:Nat} (l:Bool) (s:Symbol): (frontExpr (n:=n) (B:=B) l s).size≤5 := by
  simp [frontExpr,Expr.size]
theorem pop_expr_size {n B:Nat} (l:Bool) (i:Fin (B+1)) (a:Option Symbol):
    (popExpr (n:=n) l i a).size≤1 := by
  by_cases h:i.val+1<B+1 <;> cases l <;> simp [popExpr,h,Expr.size]
theorem push_expr_size {n B:Nat} (l:Bool) (s:Symbol) (i:Fin (B+1)) (a:Option Symbol):
    (pushExpr (n:=n) l s i a).size≤1 := by
  by_cases h:i.val=0 <;> cases l <;> simp [pushExpr,h,Expr.size]

theorem layer_expr_size {n B:Nat} (tm:TM n) (f:Field n B) : (layerExpr tm f).size≤12+40*n := by
  cases f <;> simp only [layerExpr] <;> apply dispatch_expr_size <;> intro tr
  · simp [Expr.size]
  · cases tr.move <;> simp [Expr.size,front_expr_size]
  · cases tr.move
    · exact Nat.le_trans (pop_expr_size _ _ _) (by decide)
    · exact Nat.le_trans (push_expr_size _ _ _ _) (by decide)
    · simp [Expr.size]
  · cases tr.move
    · exact Nat.le_trans (push_expr_size _ _ _ _) (by decide)
    · exact Nat.le_trans (pop_expr_size _ _ _) (by decide)
    · simp [Expr.size]

def layer {n B:Nat} (tm:TM n):List (Expr (Field n B)) := (fields n B).map (layerExpr tm)
def layerNodes {n B:Nat} (tm:TM n) : Nat := ((layer (B:=B) tm).map Expr.size).sum

theorem layer_nodes_bound {n B:Nat} (tm:TM n) :
    layerNodes (B:=B) tm≤(n+6+10*(B+1))*(12+40*n) := by
  have h (fs:List (Field n B)) : (fs.map (fun f=>(layerExpr tm f).size)).sum≤fs.length*(12+40*n) := by
    induction fs with
    | nil=>simp
    | cons f fs ih=>
      have hh:=layer_expr_size tm f
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,one_mul]
      omega
  unfold layerNodes layer
  rw [List.map_map,←fields_length]
  exact h _

/-- A layered circuit retains references to previous-row fields. It
does not substitute earlier layer expression trees into later ones. -/
def exprStep {n B:Nat} (tm:TM n) (R:Field n B→Bool) : Field n B→Bool :=
  fun f=>(layerExpr tm f).eval R

def exprRun {n B:Nat} (tm:TM n) (R:Field n B→Bool) : Nat→Field n B→Bool
  | 0=>R
  | i+1=>exprStep tm (exprRun tm R i)

def circuitNodes {n B:Nat} (tm:TM n) (T:Nat) : Nat := T*layerNodes (B:=B) tm

theorem circuit_nodes_bound {n B:Nat} (tm:TM n) (T:Nat) :
    circuitNodes (B:=B) tm T≤T*(n+6+10*(B+1))*(12+40*n) := by
  unfold circuitNodes
  rw [Nat.mul_assoc]
  exact Nat.mul_le_mul_left T (layer_nodes_bound tm)

theorem expr_run_exact {n B:Nat} (tm:TM n) (R:Row n B) (i:Nat) :
    exprRun tm (fieldBit (encode R)) i=fieldBit (encode (rowRun tm R i)) := by
  induction i with
  | zero=>rfl
  | succ i ih=>
    rw [exprRun,ih,rowRun,←advance_bits_exact]
    funext f
    exact layer_expr_exact tm _ f

theorem layered_native_accept {n:Nat} (tm:TM n) (input:PNP.Strings.BitString) (T:Nat) :
    exprRun tm (fieldBit (encode (pack (input.length+T) (initConfig tm input)))) T
      (.state ⟨n,by omega⟩)=true ↔ acceptsIn tm input T := by
  rw [expr_run_exact,rowRun_native tm input T T (by omega),←native_final_accept_iff]
  unfold fieldBit encode pack
  cases h:(steps tm (initConfig tm input) T).state with
  | running q=>
    have hq:n≠q.val:=by omega
    simp [stateCode,MachineState.isAccept,hq]
  | halted h'=>cases h' <;> simp [stateCode,MachineState.isAccept]

end ATG.PaperIVVerifier1088
