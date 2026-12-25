import GuardedNativeCodeOperations

set_option maxHeartbeats 5000000
set_option maxRecDepth 4000
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
namespace ATG.GuardedResourcePrograms
open ATG.TwoSorted ATG.TwoSorted.FullFormula
noncomputable section

abbrev CodeJudgment := Nat×Nat
abbrev RowSummary := Bool × List CodeJudgment × CodeJudgment

def wireJudg (G : List Nat) (p : Nat) : CodeJudgment := (Encodable.encode G,p)
theorem wireJudg_prim : Primrec₂ wireJudg := (Primrec.encode.comp Primrec.fst).pair Primrec.snd

theorem contains_prim {α : Type} [Primcodable α] [DecidableEq α] :
    Primrec₂ (fun (xs : List α) (a : α)=>xs.contains a) := by
  have h := (Primrec.eq : PrimrecRel (fun (a b : α)=>a=b)).exists_mem_list
  exact h.decide.of_eq (fun x=>by simp [List.contains_eq_mem])

def subsetCheck (xs ys : List Nat) : Bool := xs.all (fun x=>ys.contains x)
theorem subsetCheck_prim : Primrec₂ subsetCheck := by
  have h : PrimrecRel (fun (x:Nat) (ys:List Nat)=>ys.contains x=true) :=
    (Primrec.eq.comp (contains_prim.comp Primrec.snd Primrec.fst) (Primrec.const true))
  exact h.forall_mem_list.decide.of_eq (fun x=>by
    intro y
    apply Bool.eq_iff_iff.mpr
    simp [subsetCheck,List.all_eq_true])

def rowNumeric (A : List Nat) (xs : List Nat) : RowSummary :=
  let k:=xs.getD 0 0
  let rawG:=xs.getD 1 0
  let x:=xs.getD 2 0
  let y:=xs.getD 3 0
  let z:=xs.getD 4 0
  let G:=canonContext rawG
  let D:=canonContext x
  let N:=weakNCtx rawG
  let S:=weakSCtx rawG
  let p:=canonFullCode x
  let q:=canonFullCode y
  let r:=canonFullCode z
  let a:=canonTermCode y
  let b:=canonTermCode z
  let t:=canonTermCode x
  let v:=canonBoundCode x
  let f:=tag0 1
  let T:=tag0 2
  ([
    (List.contains (G) (p),[],wireJudg (G) (p)),
    (List.contains (A) (p),[],wireJudg (G) (p)),
    (subsetCheck (G) (D),[wireJudg (G) (q)],wireJudg (D) (q)),
    (true,[],wireJudg (G) (T)),
    (true,[wireJudg (G) (f)],wireJudg (G) (p)),
    (true,[wireJudg (G) (p),wireJudg (G) (q)],wireJudg (G) (tag2 3 (p) (q))),
    (true,[wireJudg (G) (tag2 3 (p) (q))],wireJudg (G) (p)),
    (true,[wireJudg (G) (tag2 3 (p) (q))],wireJudg (G) (q)),
    (true,[wireJudg (G) (p)],wireJudg (G) (tag2 4 (p) (q))),
    (true,[wireJudg (G) (q)],wireJudg (G) (tag2 4 (p) (q))),
    (true,[wireJudg (G) (tag2 4 (p) (q)),wireJudg (List.cons (p) (G)) (r),wireJudg (List.cons (q) (G)) (r)],wireJudg (G) (r)),
    (true,[wireJudg (List.cons (p) (G)) (q)],wireJudg (G) (tag2 5 (p) (q))),
    (true,[wireJudg (G) (tag2 5 (p) (q)),wireJudg (G) (p)],wireJudg (G) (q)),
    (true,[wireJudg (List.cons (p) (G)) (f)],wireJudg (G) (tag1 6 (p))),
    (true,[wireJudg (G) (tag1 6 (p)),wireJudg (G) (p)],wireJudg (G) (f)),
    (true,[wireJudg (List.cons (tag1 6 (p)) (G)) (f)],wireJudg (G) (p)),
    (true,[wireJudg (N) (p)],wireJudg (G) (tag1 7 (p))),
    (true,[wireJudg (G) (tag1 7 (p))],wireJudg (G) (instNCode (x) (y))),
    (true,[wireJudg (G) (instNCode (x) (y))],wireJudg (G) (tag1 8 (p))),
    (true,[wireJudg (G) (tag1 8 (p)),wireJudg (List.cons (p) (N)) (weakNCode (y))],wireJudg (G) (q)),
    (true,[wireJudg (S) (p)],wireJudg (G) (tag1 9 (p))),
    (true,[wireJudg (G) (tag1 9 (p))],wireJudg (G) (instSCode (x) (y))),
    (true,[wireJudg (G) (instSCode (x) (y))],wireJudg (G) (tag1 10 (p))),
    (true,[wireJudg (G) (tag1 10 (p)),wireJudg (List.cons (p) (S)) (weakSCode (y))],wireJudg (G) (q)),
    (true,[],wireJudg (G) (tag1 0 (tag2 2 (t) (t)))),
    (true,[wireJudg (G) (tag1 0 (tag2 2 (a) (b))),wireJudg (G) (instNCode (x) (y))],wireJudg (G) (instNCode (x) (z))),
    (true,[],wireJudg (G) (tag1 0 (tag2 3 (x) (x)))),
    (true,[wireJudg (G) (tag1 0 (tag2 3 (y) (z))),wireJudg (G) (instSCode (x) (y))],wireJudg (G) (instSCode (x) (z))),
    (true,[wireJudg (G) (tag1 0 (v))],wireJudg (G) (expandCode (x))),
    (true,[wireJudg (G) (expandCode (x))],wireJudg (G) (tag1 0 (v)))
  ] : List RowSummary).getD k (true,[],wireJudg [] T)

theorem rowNumeric_prim : Primrec₂ rowNumeric := by
  let U := List Nat × List Nat
  have hA : Primrec (fun z : U=>z.1) := Primrec.fst
  have hxs : Primrec (fun z:U=>z.2) := Primrec.snd
  have hget (i : Nat) : Primrec (fun z:U=>z.2.getD i 0) := (Primrec.list_getD 0).comp hxs (Primrec.const i)
  have hk:=hget 0
  have hrawG:=hget 1
  have hx:=hget 2
  have hy:=hget 3
  have hz:=hget 4
  have hG:=canonContext_prim.comp hrawG
  have hD:=canonContext_prim.comp hx
  have hN:=weakNCtx_prim.comp hrawG
  have hS:=weakSCtx_prim.comp hrawG
  have hp:=canonFullCode_prim.comp hx
  have hq:=canonFullCode_prim.comp hy
  have hr:=canonFullCode_prim.comp hz
  have ha:=canonTermCode_prim.comp hy
  have hb:=canonTermCode_prim.comp hz
  have ht:=canonTermCode_prim.comp hx
  have hv:=canonBoundCode_prim.comp hx
  have hf : Primrec (fun _ : U=>tag0 1) := Primrec.const _
  have hT : Primrec (fun _ : U=>tag0 2) := Primrec.const _
  have h0 := (contains_prim.comp (hG) (hp)).pair ((Primrec.const ([] : List CodeJudgment)).pair (wireJudg_prim.comp (hG) (hp)))
  have h1 := (contains_prim.comp (hA) (hp)).pair ((Primrec.const ([] : List CodeJudgment)).pair (wireJudg_prim.comp (hG) (hp)))
  have h2 := (subsetCheck_prim.comp (hG) (hD)).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) (hq)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hD) (hq)))
  have h3 := (Primrec.const true).pair ((Primrec.const ([] : List CodeJudgment)).pair (wireJudg_prim.comp (hG) (hT)))
  have h4 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) (hf)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) (hp)))
  have h5 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) (hp)) (Primrec.list_cons.comp (wireJudg_prim.comp (hG) (hq)) (Primrec.const ([] : List CodeJudgment)))).pair (wireJudg_prim.comp (hG) ((tag2_prim 3).comp (hp) (hq))))
  have h6 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag2_prim 3).comp (hp) (hq))) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) (hp)))
  have h7 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag2_prim 3).comp (hp) (hq))) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) (hq)))
  have h8 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) (hp)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag2_prim 4).comp (hp) (hq))))
  have h9 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) (hq)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag2_prim 4).comp (hp) (hq))))
  have h10 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag2_prim 4).comp (hp) (hq))) (Primrec.list_cons.comp (wireJudg_prim.comp (Primrec.list_cons.comp (hp) (hG)) (hr)) (Primrec.list_cons.comp (wireJudg_prim.comp (Primrec.list_cons.comp (hq) (hG)) (hr)) (Primrec.const ([] : List CodeJudgment))))).pair (wireJudg_prim.comp (hG) (hr)))
  have h11 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (Primrec.list_cons.comp (hp) (hG)) (hq)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag2_prim 5).comp (hp) (hq))))
  have h12 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag2_prim 5).comp (hp) (hq))) (Primrec.list_cons.comp (wireJudg_prim.comp (hG) (hp)) (Primrec.const ([] : List CodeJudgment)))).pair (wireJudg_prim.comp (hG) (hq)))
  have h13 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (Primrec.list_cons.comp (hp) (hG)) (hf)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag1_prim 6).comp (hp))))
  have h14 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag1_prim 6).comp (hp))) (Primrec.list_cons.comp (wireJudg_prim.comp (hG) (hp)) (Primrec.const ([] : List CodeJudgment)))).pair (wireJudg_prim.comp (hG) (hf)))
  have h15 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (Primrec.list_cons.comp ((tag1_prim 6).comp (hp)) (hG)) (hf)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) (hp)))
  have h16 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hN) (hp)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag1_prim 7).comp (hp))))
  have h17 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag1_prim 7).comp (hp))) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) (instNCode_prim.comp (hx) (hy))))
  have h18 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) (instNCode_prim.comp (hx) (hy))) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag1_prim 8).comp (hp))))
  have h19 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag1_prim 8).comp (hp))) (Primrec.list_cons.comp (wireJudg_prim.comp (Primrec.list_cons.comp (hp) (hN)) (weakNCode_prim.comp (hy))) (Primrec.const ([] : List CodeJudgment)))).pair (wireJudg_prim.comp (hG) (hq)))
  have h20 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hS) (hp)) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag1_prim 9).comp (hp))))
  have h21 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag1_prim 9).comp (hp))) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) (instSCode_prim.comp (hx) (hy))))
  have h22 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) (instSCode_prim.comp (hx) (hy))) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag1_prim 10).comp (hp))))
  have h23 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag1_prim 10).comp (hp))) (Primrec.list_cons.comp (wireJudg_prim.comp (Primrec.list_cons.comp (hp) (hS)) (weakSCode_prim.comp (hy))) (Primrec.const ([] : List CodeJudgment)))).pair (wireJudg_prim.comp (hG) (hq)))
  have h24 := (Primrec.const true).pair ((Primrec.const ([] : List CodeJudgment)).pair (wireJudg_prim.comp (hG) ((tag1_prim 0).comp ((tag2_prim 2).comp (ht) (ht)))))
  have h25 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag1_prim 0).comp ((tag2_prim 2).comp (ha) (hb)))) (Primrec.list_cons.comp (wireJudg_prim.comp (hG) (instNCode_prim.comp (hx) (hy))) (Primrec.const ([] : List CodeJudgment)))).pair (wireJudg_prim.comp (hG) (instNCode_prim.comp (hx) (hz))))
  have h26 := (Primrec.const true).pair ((Primrec.const ([] : List CodeJudgment)).pair (wireJudg_prim.comp (hG) ((tag1_prim 0).comp ((tag2_prim 3).comp (hx) (hx)))))
  have h27 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag1_prim 0).comp ((tag2_prim 3).comp (hy) (hz)))) (Primrec.list_cons.comp (wireJudg_prim.comp (hG) (instSCode_prim.comp (hx) (hy))) (Primrec.const ([] : List CodeJudgment)))).pair (wireJudg_prim.comp (hG) (instSCode_prim.comp (hx) (hz))))
  have h28 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) ((tag1_prim 0).comp (hv))) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) (expandCode_prim.comp (hx))))
  have h29 := (Primrec.const true).pair ((Primrec.list_cons.comp (wireJudg_prim.comp (hG) (expandCode_prim.comp (hx))) (Primrec.const ([] : List CodeJudgment))).pair (wireJudg_prim.comp (hG) ((tag1_prim 0).comp (hv))))
  have hTable := (Primrec.list_cons.comp h0 ((Primrec.list_cons.comp h1 ((Primrec.list_cons.comp h2 ((Primrec.list_cons.comp h3 ((Primrec.list_cons.comp h4 ((Primrec.list_cons.comp h5 ((Primrec.list_cons.comp h6 ((Primrec.list_cons.comp h7 ((Primrec.list_cons.comp h8 ((Primrec.list_cons.comp h9 ((Primrec.list_cons.comp h10 ((Primrec.list_cons.comp h11 ((Primrec.list_cons.comp h12 ((Primrec.list_cons.comp h13 ((Primrec.list_cons.comp h14 ((Primrec.list_cons.comp h15 ((Primrec.list_cons.comp h16 ((Primrec.list_cons.comp h17 ((Primrec.list_cons.comp h18 ((Primrec.list_cons.comp h19 ((Primrec.list_cons.comp h20 ((Primrec.list_cons.comp h21 ((Primrec.list_cons.comp h22 ((Primrec.list_cons.comp h23 ((Primrec.list_cons.comp h24 ((Primrec.list_cons.comp h25 ((Primrec.list_cons.comp h26 ((Primrec.list_cons.comp h27 ((Primrec.list_cons.comp h28 ((Primrec.list_cons.comp h29 (Primrec.const ([] : List RowSummary)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
  exact (Primrec.list_getD (true,[],wireJudg [] (tag0 2))).comp hTable hk

#print axioms contains_prim
#print axioms subsetCheck_prim
#print axioms rowNumeric_prim
end
end ATG.GuardedResourcePrograms
