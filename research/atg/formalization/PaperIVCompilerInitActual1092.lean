import PaperIVCompilerTemplate1092

namespace ATG.PaperIVCompiler1090
open ATG.PaperIVExprProgram1089 ATG.PaperIVVerifier1088 PNP.TM PNP.Strings PNP.Complexity

structure PrefixEmit where
  bits:BitString
  ticks:Nat

def emitPrefix : BitString→PrefixEmit
  | []=>⟨[false,true],3⟩
  | b::bs=>let r:=emitPrefix bs;⟨b::b::r.bits,r.ticks+2⟩

theorem emitPrefix_exact (x:BitString) :
    (emitPrefix x).bits=fixedPrefix x ∧ (emitPrefix x).ticks=2*x.length+3 := by
  induction x with
  | nil=>simp [emitPrefix,fixedPrefix,encodeSD,dbl]
  | cons b bs ih=>simp [emitPrefix,ih,fixedPrefix,encodeSD,dbl,List.length_cons];omega

def rawInit (p:BitString) (start d:U):RawField→ExprRun
  | .state t=>⟨.constant (decide (t=start)),t.length+start.length+2⟩
  | .head a=>⟨.constant (decide (a=(initTape p).head)),1⟩
  | .left _ a=>⟨.constant (decide (a=none)),1⟩
  | .right i a=>cellRaw p d (()::i) a

theorem rawInit_exact {n:Nat} (tm:TM n) (x:BitString) (d T:Nat)
    (f:Field n (verifierB x d T)):
    (rawInit (emitPrefix x).bits (u tm.start.val) (u d) (fieldToken f)).expr=
      (initRawExpr tm x d T f).expr := by
  rw [(emitPrefix_exact x).1]
  cases f <;> simp [rawInit,fieldToken,initRawExpr,u_inj,stateCode,initHead]
  all_goals rfl

theorem rawInit_cost {n:Nat} (tm:TM n) (x:BitString) (d T:Nat)
    (f:Field n (verifierB x d T)):
    (rawInit (emitPrefix x).bits (u tm.start.val) (u d) (fieldToken f)).ticks≤
      2*n+2*x.length+d+7 := by
  rw [(emitPrefix_exact x).1]
  cases f with
  | state i=>simp [rawInit,fieldToken,u];omega
  | head a=>simp [rawInit,fieldToken]
  | left i a=>simp [rawInit,fieldToken]
  | right i a=>
    change (cellRaw (fixedPrefix x) (u d) (u (i.val+1)) a).ticks≤_
    have h:=cellRaw_cost (fixedPrefix x) d (i.val+1) a
    rw [ATG.PaperIVVerifier1088.prefix_length] at h
    omega

def initTemplateActual {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):FamilyRun :=
  let p:=emitPrefix x
  let B:=verifierB x d T
  let fs:=rawFields (u n) (u B)
  let es:=emitExprs (rawInit p.bits (u tm.start.val) (u d)) fs
  let r:=compileForestRaw (u d) es.exprs
  ⟨r.result,es.ticks+r.ticks+p.ticks+fieldListCost (u n) (u B)⟩

theorem initTemplateActual_exact {n:Nat} (tm:TM n) (x:BitString) (d T:Nat):
    (initTemplateActual tm x d T).result=rawFamily (initFamily tm x d T) := by
  simp only [initTemplateActual,rawFields_exact,emitExprs_exact,List.map_map,Function.comp_def,rawInit_exact]
  simpa [initTemplate,emitExprs_exact] using initTemplate_exact tm x d T

theorem initTemplateActual_cost {n:Nat} (tm:TM n) (x:BitString) (d T N:Nat)
    (hd:d≤N) (hF:8*(fields n (verifierB x d T)).length≤N):
    (initTemplateActual tm x d T).ticks≤
      1+(fields n (verifierB x d T)).length*(2*n+2*x.length+d+8)+
      (1+2*(fields n (verifierB x d T)).length*(200*(N+1)^3)+
       (fields n (verifierB x d T)).length*(100*(N+1)^3+1))+2*x.length+3+
      100*(n+verifierB x d T+4)^2 := by
  let fs:=rawFields (u n) (u (verifierB x d T))
  have he:=emitExprs_cost (rawInit (emitPrefix x).bits (u tm.start.val) (u d)) fs
    (2*n+2*x.length+d+7) (by
      intro a ha
      rw [show fs=rawFields (u n) (u (verifierB x d T)) from rfl,rawFields_exact] at ha
      obtain ⟨f,_,rfl⟩:=List.mem_map.mp ha
      exact rawInit_cost tm x d T f)
  have hc:=compileFamilyRaw_cost
    (fun i:Fin (fields n (verifierB x d T)).length=>initLayerExpr tm x d T (fieldAt i))
    N 2 hd (by omega) (by omega) (fun i=>init_layer_size tm x d T (fieldAt i))
  have hfield:=fieldListCost_bound n (verifierB x d T)
  have hlen:fs.length=(fields n (verifierB x d T)).length:=by simp [fs,rawFields_exact]
  rw [hlen] at he
  have hh : (emitExprs (rawInit (emitPrefix x).bits (u tm.start.val) (u d)) fs).exprs=
      (emitExprs (initRawExpr tm x d T) (fields n (verifierB x d T))).exprs := by
    simp only [fs,emitExprs_exact,rawFields_exact,List.map_map,Function.comp_def,rawInit_exact]
  simp only [initTemplateActual]
  change (emitExprs (rawInit (emitPrefix x).bits (u tm.start.val) (u d)) fs).ticks+
    (compileForestRaw (u d) (emitExprs (rawInit (emitPrefix x).bits (u tm.start.val) (u d)) fs).exprs).ticks+
    (emitPrefix x).ticks+fieldListCost (u n) (u (verifierB x d T))≤_
  rw [hh,initExprList_exact,(emitPrefix_exact x).2]
  have hmul:(fields n (verifierB x d T)).length*2=2*(fields n (verifierB x d T)).length:=by omega
  rw [hmul] at hc
  exact Nat.add_le_add (Nat.add_le_add_right (Nat.add_le_add he hc) _) hfield

end ATG.PaperIVCompiler1090
