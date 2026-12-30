import ByteCore2561
namespace EFNative2545

theorem branch_sound {A fs ls db base n exts k rule np prem r c n' exts'}
    (hA : ArenaRel A fs) (hL : LinesRel fs ls db) (hD : Derives base n db)
    (hps : prem.size=np)
    (h : branch A k rule np prem r n exts ls=some (c,n',exts'))
    {mv : Nat} (hm : A.mv[k]?=some mv) (hb : mv≤n') :
    ∃ f, fs[k]?=some f ∧ Derives base n' (db++[f]) ∧ LinesRel fs (ls.push k) (db++[f]) := by
  by_cases hr:rule=100
  · simp only [branch,hr,if_pos] at h
    by_cases hn:np=0
    · simp [hn] at h
      obtain ⟨⟨z,r'⟩,hz,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨⟨a,r''⟩,ha,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨⟨b,r'''⟩,hb',h⟩:=Option.bind_eq_some_iff.mp h
      dsimp only at h
      by_cases hz': z=n+1 ∧ max a.1 b.1≤n
      · have hx : ¬(¬z=n+1 ∨ n<max a.1 b.1) := by omega
        simp only [if_neg hx] at h
        obtain ⟨zf,hzf,h⟩:=Option.bind_eq_some_iff.mp h
        obtain ⟨af,haf,h⟩:=Option.bind_eq_some_iff.mp h
        obtain ⟨bf,hbf,h⟩:=Option.bind_eq_some_iff.mp h
        obtain ⟨gate,hg,h⟩:=Option.bind_eq_some_iff.mp h
        obtain ⟨eq,he,h⟩:=Option.bind_eq_some_iff.mp h
        by_cases hk:k=eq
        · simp [hk] at h
          obtain ⟨_,hz'',_⟩:=h
          subst n'
          have haBound : a.1≤n:=Nat.le_trans (Nat.le_max_left ..) hz'.2
          have hbBound : b.1≤n:=Nat.le_trans (Nat.le_max_right ..) hz'.2
          rw [←hk] at he
          exact ⟨_,native_extension_bridge hA hL hD hz'.1 haBound hbBound hzf haf hbf hg he⟩
        · simp [hk] at h
      · have hx : ¬z=n+1 ∨ n<max a.1 b.1 := by omega
        simp [hx] at h
    · simp [hn] at h
  · simp only [branch,hr] at h
    change (rules[rule]?).bind (fun x=>_) = some (c,n',exts') at h
    obtain ⟨⟨arity,ps,out⟩,hRule,h⟩:=Option.bind_eq_some_iff.mp h
    dsimp only at h
    by_cases hlen: np=ps.length
    · simp [hlen] at h
      obtain ⟨⟨env,r'⟩,henv,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨s,hs,h⟩:=Option.bind_eq_some_iff.mp h
      have hsList := hs
      rw [←Array.forIn_toList] at hsList
      obtain ⟨h0,hAll⟩:=envLoop_ok hsList
      simp [h0 rfl] at h
      obtain ⟨t,ht,h⟩:=Option.bind_eq_some_iff.mp h
      obtain ⟨h1,hPrem⟩:=pairLoop_eq ht rfl
      simp [h1] at h
      obtain ⟨k',hk',h⟩:=Option.bind_eq_some_iff.mp h
      by_cases hk:k=k'
      · simp [hk] at h
        obtain ⟨_,hn',_⟩:=h
        subst n'
        have hrB:= (Array.getElem?_eq_some_iff.mp hRule).1
        have hrEq := (Array.getElem?_eq_some_iff.mp hRule).2
        have hSize : (rules[rule]).2.1.length=prem.toList.length := by
          simp [hrEq,hps,hlen]
        have hEnv : ∀ j i : Nat, env[j]?=some i → ∃ m,A.mv[i]?=some m := by
          intro j i hi
          have hmem : i∈env.toList := List.mem_of_getElem? (by simpa [Array.getElem?_toList] using hi)
          obtain ⟨m,hm,_⟩:=hAll i hmem
          exact ⟨m,hm⟩
        have hp : forIn ((rules[rule]).2.1.zip prem.toList) () (premStep A ls env)=some () := by simpa [hrEq] using hPrem
        have ho : pnode A env (rules[rule]).2.2=some k := by simpa [hrEq,hk] using hk'
        exact native_inference_bridge hA hL hD hrB hSize hEnv hp ho hm hb
      · simp [hk] at h
    · simp [hlen] at h

theorem recordStep_ok {A fs cap base s t}
    (hA : ArenaRel A fs) (hi : lineInv base fs s)
    (h : recordStep A cap s=some t) :
    lineInv base fs (match t with | .yield u | .done u=>u) := by
  obtain ⟨flag,c,exts,ls,n,total⟩:=s
  obtain ⟨hf,db,hD,hL⟩:=hi
  unfold recordStep at h
  change (readNat c).bind (fun p=>_) = some t at h
  obtain ⟨⟨k,r⟩,hk,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨⟨rule,r⟩,hrule,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨⟨np,r⟩,hnp,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨⟨prem,r⟩,hprem,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨mv,hmv,h⟩:=Option.bind_eq_some_iff.mp h
  obtain ⟨⟨c',n',exts'⟩,hbranch,h⟩:=Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  · contradiction
  · rename_i hb
    obtain ⟨cost,hcost,h⟩:=Option.bind_eq_some_iff.mp h
    split at h
    · contradiction
    · simp at h
      subst t
      obtain ⟨f,hf,hD',hL'⟩:=branch_sound hA hL hD (manyNat_size hprem) hbranch hmv (by omega)
      exact ⟨rfl,db++[f],hD',hL'⟩

theorem recordLoop_ok {A fs cap base count s t}
    (hA : ArenaRel A fs) (hi : lineInv base fs s)
    (h : forIn [:count] s (fun _ s=>recordStep A cap s)=some t) :
    lineInv base fs t := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  exact forInListInv _ _ (lineInv base fs)
    (fun _ s t hs ht=>by cases t <;> exact recordStep_ok hA hs ht) hi h

#print axioms branch_sound
#print axioms recordStep_ok
#print axioms recordLoop_ok

end EFNative2545
