import ByteCore2561
namespace EFNative2545

theorem env_cont_unfold {A : Arena} {n : Nat} (xs : Array Nat) {α : Type} (f : Option α) (g : EFResult → Option α) :
    (forIn xs (⟨none,PUnit.unit⟩ : TinyState)
      (fun j _=>(A.mv[j]?).bind (fun v=>if v>n then none else some (.yield ⟨none,PUnit.unit⟩)))).bind
      (fun s=>match s.fst with | none=>f | some a=>g a) =
    (forIn xs (⟨none,PUnit.unit⟩ : TinyState)
      (fun j _=>(A.mv[j]?).bind (fun v=>if v>n then none else some (.yield ⟨none,PUnit.unit⟩)))).bind
      (fun s=>if s.fst.isSome then none else f) := by
  exact env_cont xs f g

theorem pair_cont_unfold {A : Arena} {ls env : Array Nat} (xs : List (Pat × Nat)) {α : Type} (f : Option α) (g : EFResult → Option α) :
    (forIn xs (⟨none,PUnit.unit⟩ : TinyState)
      (fun x _=>(ls[x.2]?).bind (fun old=>(pnode A env x.1).bind (fun expect=>if old=expect then some (.yield ⟨none,PUnit.unit⟩) else none)))).bind
      (fun s=>match s.fst with | none=>f | some a=>g a) =
    (forIn xs (⟨none,PUnit.unit⟩ : TinyState)
      (fun x _=>(ls[x.2]?).bind (fun old=>(pnode A env x.1).bind (fun expect=>if old=expect then some (.yield ⟨none,PUnit.unit⟩) else none)))).bind
      (fun s=>if s.fst.isSome then none else f) := by
  have he : pairStep A ls env = (fun x _=>(ls[x.2]?).bind (fun old=>(pnode A env x.1).bind (fun expect=>if old=expect then some (.yield ⟨none,PUnit.unit⟩) else none))) := by
    funext x s
    unfold pairStep
    cases h1:ls[x.2]? <;> cases h2:pnode A env x.1 <;> simp
  rw [←he]
  exact pair_cont xs f g

theorem optCongr {α β : Type} (x : Option α) (f g : α→Option β)
    (h : ∀ a,f a=g a) : x.bind f=x.bind g := by
  rw [funext h]

theorem optBoth {α β : Type} {x y : Option α} {f g : α→Option β}
    (h : x=y) (h' : ∀ a,f a=g a) : x.bind f=y.bind g := by
  rw [h,funext h']

theorem listLoopCongr {α β : Type} (xs : List α) (s : β)
    (f g : α→β→Option (ForInStep β)) (h : ∀ a b,f a b=g a b) :
    forIn xs s f=forIn xs s g := by rw [funext (fun a=>funext (h a))]

theorem optBothOn {α β : Type} {x y : Option α} {f g : α→Option β}
    (h : x=y) (h' : ∀ a,y=some a→f a=g a) : x.bind f=y.bind g := by
  rw [h]
  cases he:y with
  | none => rfl
  | some a => exact h' a he

set_option maxHeartbeats 1000000 in
theorem checkEF_factored (raw proof : ByteArray) :
    checkEF raw proof=checkFactored raw proof := by
  simp [checkEF,checkFactored,recordStep,branch,Option.bind_assoc,bind_ite]
  by_cases hb : proof = ByteArray.empty ∨ ¬proof[proof.size-1]! = 1
  · rw [if_pos hb,if_pos hb]
  · rw [if_neg hb,if_neg hb]
    apply optCongr
    intro ar
    apply optCongr
    intro cn
    apply optCongr
    intro tgt
    apply optCongr
    intro co
    by_cases hc : co.1>co.2.w.size-co.2.i-1
    · simp [hc]
    · rw [if_neg hc,if_neg hc]
      -- Goal is same outer forIn and continuation with pointwise-equivalent body.
      apply optBoth
      · apply listLoopCongr
        intro j s
        apply optCongr
        intro k
        apply optCongr
        intro rule
        apply optCongr
        intro np
        apply optCongr
        intro prem
        apply optCongr
        intro mv
        by_cases hr:rule.1=100
        · rw [if_pos hr,if_pos hr]
        · rw [if_neg hr,if_neg hr]
          apply optCongr
          intro specs
          by_cases hn : np.1=specs.2.1.length
          · rw [if_pos hn,if_pos hn]
            apply optCongr
            intro env
            apply optBothOn
            · rfl
            · intro e hE
              rw [←Array.forIn_toList] at hE
              have hf:e.fst=none := (envLoop_ok hE).1 rfl
              simp only [hf,Option.isSome_none,Bool.false_eq_true,if_false]
              apply optBothOn
              · apply listLoopCongr
                intro x st
                unfold pairStep
                cases h1:s.snd.snd.snd.fst[x.2]? <;> cases h2:pnode ar.fst env.fst x.1 <;> simp
              · intro t hT
                have ht:t.fst=none := (pairLoop_eq hT rfl).1
                simp [ht]
          · rw [if_neg hn,if_neg hn]
      · intro s
        cases s.fst <;> rfl

#print axioms checkEF_factored
end EFNative2545
