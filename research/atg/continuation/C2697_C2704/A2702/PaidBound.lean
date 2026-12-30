import GuardedSource
namespace ATG.PaperII.CensusSpecialize2702
open PCMClocked PCMEnum PCMNativeCert RawGuard2694 ConePack
open PaperI.Native

theorem field_paid (L:List Word)(w:Word)(hm:w∈L):w.length≤(encode L).length := by
  induction L with
  | nil=>simp at hm
  | cons a L ih=>
    rw [encode_cons_length]
    rcases List.mem_cons.mp hm with h|h
    · subst a;omega
    · have := ih h;omega

theorem rawCert_paid (r:Routine)(x wire a:Word)(c:Cert)
    (hd:decodeCert wire=some c)
    (hcode:(parseMarked .search r.code).isSome=true)
    (hx:(unmark x).isSome=true)
    (h:searchCert r x c=some a):
    (base x)^r.degree ≤ wire.length := by
  unfold searchCert at h
  have h1:(parseMarked .search r.code).isNone=false := by
    cases he:parseMarked .search r.code <;> simp_all
  have h2:(unmark x).isNone=false := by
    cases he:unmark x <;> simp_all
  simp only [h1,h2,Bool.false_or] at h
  cases hl:fullLast .search r.code x r.degree c with
  | none=>simp [hl,Bind.bind,Option.bind] at h
  | some p=>
    have hc:exactClock x r.degree c=true:=by
      unfold fullLast at hl
      split at hl
      · assumption
      · simp at hl
    have ht:tau c=(base x)^r.degree := (exactClock_sound hc).2.2
    have he:encodeCert c=wire := by
      unfold decodeCert at hd
      cases he:decode wire with
      | none=>simp [he,Bind.bind,Option.bind] at hd
      | some L=>
        rcases L with _|⟨t,L⟩
        · simp [he,Bind.bind,Option.bind] at hd
        rcases L with _|⟨d,L⟩
        · simp [he,Bind.bind,Option.bind] at hd
        rcases L with _|⟨z,L⟩
        · simp [he,Bind.bind,Option.bind] at hd
        rcases L with _|⟨k,L⟩
        · simp [he,Bind.bind,Option.bind] at hd
        cases L with
        | cons a L=>simp [he,Bind.bind,Option.bind] at hd
        | nil=>
          cases hcl:decode k with
          | none=>simp [he,hcl,Bind.bind,Option.bind] at hd
          | some clk=>
            have hce:({time:=t,degree:=d,trace:=z,clock:=clk}:Cert)=c:=by
              simpa [he,hcl,Bind.bind,Option.bind] using hd
            subst c
            unfold encodeCert
            rw [decode_sound _ _ hcl,decode_sound _ _ he]
    rw [←ht,←he]
    exact field_paid _ _ (by simp)

theorem failedMenu_paid (r:Routine)(F:Word)(xs ws:List Word)(x:Word)
    (H:failedMenu r F xs ws=true)(hm:x∈xs)
    (hc:(parseMarked .search r.code).isSome=true)
    (hx:(unmark x).isSome=true):
    ∃ w∈ws,(base x)^r.degree≤w.length := by
  induction xs generalizing ws with
  | nil=>simp at hm
  | cons a xs ih=>cases ws with
    | nil=>simp [failedMenu] at H
    | cons w ws=>
      simp only [failedMenu,Bool.and_eq_true] at H
      rcases List.mem_cons.mp hm with he|hm
      · subst a
        have hh:=H.1
        cases hd:decodeCert w with
        | none=>simp [hd,Bind.bind,Option.bind] at hh
        | some c=>
          cases he:searchCert r x c with
          | none=>simp [hd,he,Bind.bind,Option.bind] at hh
          | some out=>
            exact ⟨w,by simp,rawCert_paid r x w out c hd hc hx he⟩
      · obtain ⟨w,hw,hb⟩:=ih ws H.2 hm
        exact ⟨w,List.mem_cons_of_mem _ hw,hb⟩

theorem failedPrefix_paid (atRecipe:Nat→Routine)(i j:Nat)(F wire:Word)(inputs:Nat→List Word)(x:Word)
    (H:failedPrefix atRecipe i F inputs wire=true)(hj:j≤i)(hm:x∈inputs j)
    (hc:(parseMarked .search (atRecipe j).code).isSome=true)
    (hx:(unmark x).isSome=true):
    (base x)^(atRecipe j).degree≤wire.length := by
  unfold failedPrefix at H
  cases hd:decode wire with
  | none=>simp [hd] at H
  | some stages=>
    simp only [hd,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at H
    have hr:=H.2 j (List.mem_range.mpr (by omega))
    have hlt:j<stages.length:=by omega
    have hget:stages[j]?.getD []=stages[j]:=by simp [List.getElem?_eq_getElem hlt]
    rw [hget] at hr
    cases he:decode stages[j] with
    | none=>simp [he] at hr
    | some ws=>
      simp only [he] at hr
      obtain ⟨w,hw,hb⟩:=failedMenu_paid _ _ _ _ _ hr hm hc hx
      have h1:=field_paid ws w hw
      rw [decode_sound _ _ he] at h1
      have h2:=field_paid stages stages[j] (List.getElem_mem hlt)
      rw [decode_sound _ _ hd] at h2
      omega

theorem fixed_degree_prefix_cap (atRecipe:Nat→Routine)(i j m p:Nat)(F wire:Word)
    (inputs:Nat→List Word)(x:Word)
    (H:failedPrefix atRecipe i F inputs wire=true)
    (hm:x∈inputs j)(hc:(parseMarked .search (atRecipe j).code).isSome=true)
    (hx:(unmark x).isSome=true)(hb:m+2≤base x)
    (hd:p<(atRecipe j).degree)(size:wire.length≤(m+2)^p):
    i<j := by
  by_cases hji:j≤i
  · have h:=failedPrefix_paid _ _ _ _ _ _ _ H (by omega) hm hc hx
    have hbase: (m+2)^(atRecipe j).degree ≤ (base x)^(atRecipe j).degree :=
      Nat.pow_le_pow_left hb _
    have hstrict: (m+2)^p < (m+2)^(atRecipe j).degree :=
      Nat.pow_lt_pow_right (by omega) hd
    omega
  · omega

#print axioms field_paid
#print axioms rawCert_paid
#print axioms failedMenu_paid
#print axioms failedPrefix_paid
#print axioms fixed_degree_prefix_cap
end ATG.PaperII.CensusSpecialize2702
