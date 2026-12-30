import RawWidth2561
import OriginalSound2561
import PaperII
namespace EFNative2545
open ATG.PaperII

def historicLit (l : Lit) : ATG.PaperII.Literal := ⟨l.1-1,l.2⟩
def historicClauseMap (c : Array Lit) : List ATG.PaperII.Literal :=
  c.toList.map historicLit

def wordBytes (w : ATG.PaperII.Word) : ByteArray :=
  ⟨(w.map (fun b=>if b then (1 : UInt8) else 0)).toArray⟩

def tokenBits (t : Nat) : ATG.PaperII.Word :=
  [t/4%2==1,t/2%2==1,t%2==1]

def remaining (ts : Array Nat) (i : Nat) : ATG.PaperII.Word :=
  ((ts.toList.drop i).flatMap tokenBits) ++ [true]

theorem token_head {ts : Array Nat} {i x : Nat} {xs : List Nat}
    (h : ts.toList.drop i=x::xs) :
    i<ts.size ∧ ts[i]! = x ∧ ts.toList.drop (i+1)=xs := by
  have hlt:i<ts.size := by
    have hl:=congrArg List.length h
    simp [List.length_drop] at hl
    omega
  have hdrop := List.drop_eq_getElem_cons (l:=ts.toList) (i:=i) (by simpa using hlt)
  rw [h] at hdrop
  simp at hdrop
  refine ⟨hlt,?_,hdrop.2.symm⟩
  simpa [getElem!_pos ts i hlt] using hdrop.1.symm

theorem token_rest {ts : Array Nat} {i : Nat} (h : i<ts.size) :
    remaining ts i=tokenBits ts[i]! ++ remaining ts (i+1) := by
  unfold remaining
  rw [List.drop_eq_getElem_cons (l:=ts.toList) (i:=i) (by simpa using h)]
  simp [getElem!_pos ts i h,List.flatMap_cons,List.append_assoc]

def TokScan (ts : Array Nat) (i : Nat) (s : RawParser.State) : Option ATG.PaperII.CNF :=
  RawParser.scan (remaining ts i) s

theorem nameStep_scan {ts cs ls p s t}
    (h : nameStep ts s=some t) :
    TokScan ts s.fst (.name cs ls p s.snd) =
    TokScan ts (match t with | .yield u | .done u=>u.fst)
      (.name cs ls p (match t with | .yield u | .done u=>u.snd)) := by
  unfold nameStep at h
  by_cases hb : s.fst<ts.size && ts[s.fst]! == 4
  · simp [hb] at h
    subst t
    have hi:s.fst<ts.size := (by simpa using hb : s.fst<ts.size ∧ ts[s.fst]! = 4).1
    have ht:ts[s.fst]! = 4 := (by simpa using hb : s.fst<ts.size ∧ ts[s.fst]! = 4).2
    unfold TokScan
    rw [token_rest hi,ht]
    rfl
  · simp [hb] at h
    subst t
    rfl

theorem nameLoop_scan {ts cs ls p k s t}
    (h : forIn [:k] s (fun _ s=>nameStep ts s)=some t) :
    TokScan ts s.fst (.name cs ls p s.snd)=TokScan ts t.fst (.name cs ls p t.snd) := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  exact forInListInv _ _ (fun u : MProd Nat Nat=>TokScan ts s.fst (.name cs ls p s.snd)=TokScan ts u.fst (.name cs ls p u.snd))
    (fun _ u t hu ht=>by cases t <;> exact hu.trans (nameStep_scan ht)) rfl h

#print axioms token_rest
#print axioms nameLoop_scan


def clScan (ts : Array Nat) (orig : ATG.PaperII.CNF) (s : RawCState) : Option ATG.PaperII.CNF :=
  if s.snd.snd.fst then
    TokScan ts s.snd.snd.snd.fst (.outside (historicClauseMap s.snd.fst::orig))
  else
    TokScan ts s.snd.snd.snd.fst (.inside orig (historicClauseMap s.snd.fst).reverse)

theorem historic_push (cl : Array Lit) (l : Lit) :
    (historicClauseMap (cl.push l)).reverse=historicLit l::(historicClauseMap cl).reverse := by
  simp [historicClauseMap]

theorem rawCStep_scan {ts orig s t}
    (hc : s.snd.snd.fst=false) (h : rawCStep ts s=some t) :
    (clScan ts orig s=clScan ts orig (match t with | .yield u | .done u=>u)) ∧
    (match t with | .yield u=>u.snd.snd.fst=false | .done u=>u.snd.snd.fst=true) := by
  obtain ⟨flag,cl,closed,i,n⟩:=s
  change closed=false at hc
  subst closed
  by_cases hi:i≥ts.size
  · simp [rawCStep,hi] at h
  · by_cases hs:ts[i]! = 1
    · simp [rawCStep,hi,hs] at h
      subst t
      constructor
      · simp only [clScan,TokScan]
        rw [token_rest (by omega),hs]
        simp [tokenBits,RawParser.scan]
      · rfl
    · by_cases hsign : ts[i]! != 2 && ts[i]! != 3
      · simp [rawCStep,hi,hs,hsign] at h
      · simp [rawCStep,hi,hs,hsign] at h
        obtain ⟨⟨i',name⟩,hr,h⟩:=Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · contradiction
        · rename_i hvalid
          simp at h
          subst t
          have hsign' : ts[i]! = 2 ∨ ts[i]! = 3 := by
            by_cases hx:ts[i]! = 2
            · exact Or.inl hx
            · exact Or.inr (by simpa [hx] using hsign)
          have hvalid' : name≠0 ∧ i'<ts.size ∧ ts[i']! = 5 := by
            have hh : (name≠0 ∧ i'<ts.size) ∧ ts[i']! = 5 := by simpa [not_or] using hvalid
            exact ⟨hh.1.1,hh.1.2,hh.2⟩
          have hr' : forIn [:ts.size-(i+1)] (⟨i+1,0⟩ : MProd Nat Nat) (fun _ s=>nameStep ts s)=some ⟨i',name⟩ := by simpa using hr
          have hn := nameLoop_scan (cs:=orig) (ls:=(historicClauseMap cl).reverse) (p:=ts[i]! == 2) hr'
          constructor
          · simp only [clScan,TokScan,Bool.false_eq_true,if_false]
            have hs' : RawParser.scan (remaining ts i) (.inside orig (historicClauseMap cl).reverse) =
                RawParser.scan (remaining ts (i+1)) (.name orig (historicClauseMap cl).reverse (ts[i]! == 2) 0) := by
              rw [token_rest (by omega)]
              rcases hsign' with h2|h3
              · rw [h2]; rfl
              · rw [h3]; rfl
            rw [hs']
            change RawParser.scan (remaining ts (i+1)) _ = _
            change RawParser.scan (remaining ts (i+1)) _ = RawParser.scan (remaining ts i') _ at hn
            rw [hn,token_rest hvalid'.2.1,hvalid'.2.2]
            rw [historic_push]
            obtain ⟨j,hj⟩:=Nat.exists_eq_succ_of_ne_zero hvalid'.1
            subst name
            rfl
          · rfl


def oldClauses : RawParser.State → ATG.PaperII.CNF
| .outside cs => cs
| .inside cs _ => cs
| .name cs _ _ _ => cs

theorem scan_preserves_old {w s f}
    (h : RawParser.scan w s=some f) :
    ∀ c∈oldClauses s,c∈f := by
  induction w,s using RawParser.scan.induct generalizing f with
  | case1 cs =>
    simp [RawParser.scan,oldClauses] at h ⊢
    simp [←h]
  | case2 tail cs ih =>
    exact ih (by simpa [RawParser.scan] using h)
  | case3 tail cs ls ih =>
    intro c hc
    apply ih (by simpa [RawParser.scan] using h) c
    simp [oldClauses] at hc ⊢
    exact Or.inr hc
  | case4 positive tail cs ls ih =>
    exact ih (by simpa [RawParser.scan] using h)
  | case5 tail cs ls p n ih =>
    exact ih (by simpa [RawParser.scan] using h)
  | case6 tail cs ls p n ih =>
    exact ih (by simpa [RawParser.scan] using h)
  | case7 t x h1 h2 h3 h4 h5 h6 =>
    rw [RawParser.scan.eq_7 t x h1 h2 h3 h4 h5 h6] at h
    contradiction

theorem rawCLoop_scan {ts orig k s t}
    (hc : s.snd.snd.fst=false)
    (h : forIn [:k] s (fun _ s=>rawCStep ts s)=some t) :
    clScan ts orig s=clScan ts orig t := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  simp only [Std.Range.size] at h
  simp at h
  generalize he : List.range' 0 k = xs at h
  clear he k
  induction xs generalizing s with
  | nil => simp at h; subst t;rfl
  | cons x xs ih =>
    rw [List.forIn_cons] at h
    cases ht:rawCStep ts s with
    | none => simp [ht] at h
    | some u =>
      obtain ⟨h1,h2⟩:=rawCStep_scan (orig:=orig) hc ht
      cases u with
      | done z =>
        simp [ht] at h
        subst t
        exact h1
      | yield z =>
        simp [ht] at h
        exact h1.trans (ih h2 h)

def positiveNames (cl : Array Lit) : Prop :=
  ∀ l∈cl.toList,0<l.1

theorem rawCStep_positive {ts s t} (hi : positiveNames s.snd.fst) (h : rawCStep ts s=some t) :
    positiveNames (match t with | .yield u | .done u=>u.snd.fst) := by
  obtain ⟨flag,cl,closed,i,n⟩:=s
  by_cases hi':i≥ts.size
  · simp [rawCStep,hi'] at h
  · by_cases hclose:ts[i]! = 1
    · simp [rawCStep,hi',hclose] at h
      subst t
      exact hi
    · by_cases hsign : ts[i]! != 2 && ts[i]! != 3
      · simp [rawCStep,hi',hclose,hsign] at h
      · simp [rawCStep,hi',hclose,hsign] at h
        obtain ⟨⟨i',name⟩,hr,h⟩:=Option.bind_eq_some_iff.mp h
        dsimp only at h
        split at h
        · contradiction
        · rename_i hvalid
          simp at h
          subst t
          have hn : name≠0 := by
            have hh : (name≠0 ∧ i'<ts.size) ∧ ts[i']! = 5 := by simpa [not_or] using hvalid
            exact hh.1.1
          intro l hl
          simp at hl
          rcases hl with hl|rfl
          · exact hi l (Array.mem_toList_iff.mpr hl)
          · omega

theorem rawCLoop_positive {ts k s t}
    (hi : positiveNames s.snd.fst)
    (h : forIn [:k] s (fun _ s=>rawCStep ts s)=some t) : positiveNames t.snd.fst := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  exact forInListInv _ _ (fun s : RawCState=>positiveNames s.snd.fst)
    (fun _ s t hs ht=>by cases t <;> exact rawCStep_positive hs ht) hi h

#print axioms rawCStep_scan
#print axioms scan_preserves_old
#print axioms rawCLoop_scan
#print axioms rawCLoop_positive

def HistoricSat (v : Nat→Bool) (f : ATG.PaperII.CNF) : Prop :=
  ∀ c∈f, ∃ l∈c,v (l.zeroBasedName+1)=l.positive

theorem dedupLoop_keep {α : Type} [BEq α] [LawfulBEq α]
    (xs ys : List α) (l : α) (hm : l∈xs ∨ l∈ys) :
    l∈List.eraseDupsBy.loop (· == ·) xs ys := by
  induction xs generalizing ys with
  | nil => simp [List.eraseDupsBy.loop] at hm ⊢; exact hm
  | cons x xs ih =>
    unfold List.eraseDupsBy.loop
    split
    · rename_i he
      apply ih
      rcases hm with hm|hm
      · rcases List.mem_cons.mp hm with rfl|hm
        · right
          obtain ⟨y,hy,heq⟩:=List.any_eq_true.mp he
          have hxy:l=y := beq_iff_eq.mp heq
          rw [hxy];exact hy
        · exact Or.inl hm
      · exact Or.inr hm
    · apply ih
      rcases hm with hm|hm
      · rcases List.mem_cons.mp hm with rfl|hm
        · exact Or.inr (by simp)
        · exact Or.inl hm
      · exact Or.inr (by simp [hm])

theorem sortedClause_keep {cl : Array Lit} {l : Lit} (h : l∈cl.toList) :
    l∈(sortedClause cl).toList := by
  unfold sortedClause
  simp
  unfold List.eraseDups List.eraseDupsBy
  exact dedupLoop_keep _ [] l (Or.inl (List.mem_mergeSort.mpr h))

theorem historic_lit_recover {l : Lit} (hp:0<l.1) :
    (historicLit l).zeroBasedName+1=l.1 := by
  simp [historicLit]
  omega

theorem sortedClause_sat {v cl}
    (hp : positiveNames cl)
    (h : ∃ l∈historicClauseMap cl,v (l.zeroBasedName+1)=l.positive) :
    SatClause v (sortedClause cl).toList := by
  obtain ⟨l,hl,hv⟩:=h
  obtain ⟨p,hp',rfl⟩:=List.mem_map.mp hl
  rw [historic_lit_recover (hp p hp')] at hv
  exact ⟨p,sortedClause_keep hp',hv⟩

def rawSemInv (ts : Array Nat) (v : Nat→Bool) (s : RawFState) : Prop :=
  s.fst=none ∧
  (∃ orig f, TokScan ts s.snd.snd.fst (.outside orig)=some f ∧ HistoricSat v f) ∧
  ∀ c∈s.snd.fst.toList,SatClause v c.toList

theorem rawFStep_scan_sat {ts v s t}
    (hi : rawSemInv ts v s) (h : rawFStep ts s=some t) :
    rawSemInv ts v (match t with | .yield u | .done u=>u) := by
  obtain ⟨flag,cnf,i,n⟩:=s
  obtain ⟨hf,⟨orig,f,hscan,hsat⟩,hcs⟩:=hi
  by_cases hi':i=ts.size
  · simp [rawFStep,hi'] at h; subst t
    exact ⟨rfl,⟨orig,f,by simpa [hi'] using hscan,hsat⟩,hcs⟩
  · by_cases hstart:ts[i]! = 0
    · simp [rawFStep,hi',hstart] at h
      obtain ⟨out,hout,h⟩:=Option.bind_eq_some_iff.mp h
      have hout' : forIn [:ts.size-(i+1)] (⟨none,#[],false,i+1,n⟩ : RawCState) (fun _ s=>rawCStep ts s)=some out := by simpa using hout
      have hi2 : clauseInv n (⟨none,#[],false,i+1,n⟩ : RawCState) := ⟨rfl,Nat.le_refl _,by simp [clauseBound]⟩
      obtain ⟨hhf,hmono,hbound⟩:=rawCLoop_ok hi2 hout'
      have hpositive:=rawCLoop_positive (by simp [positiveNames]) hout'
      have hclscan:=rawCLoop_scan (orig:=orig) rfl hout'
      obtain ⟨flag',cl,closed,i',n'⟩:=out
      change flag'=none at hhf
      subst flag'
      dsimp only at h
      split at h
      · contradiction
      · rename_i hclosed
        have hc : closed=true := by simpa using hclosed
        subst closed
        simp at h;subst t
        have hs0 : TokScan ts (i+1) (.inside orig []) = some f := by
          change TokScan ts i (.outside orig)=some f at hscan
          -- Opening token is known in range because accepted clause scanner.
          have hlt : i<ts.size := by
            by_cases hx:i<ts.size
            · exact hx
            · have hcount:ts.size-(i+1)=0 := by omega
              simp [hcount] at hout
          unfold TokScan at hscan ⊢
          rw [token_rest hlt,hstart] at hscan
          exact hscan
        have hs1 : TokScan ts i' (.outside (historicClauseMap cl::orig))=some f := by
          have he : historicClauseMap (#[] : Array Lit)=[] := rfl
          simpa [clScan,he,hs0] using hclscan.symm
        refine ⟨rfl,⟨historicClauseMap cl::orig,f,hs1,hsat⟩,?_⟩
        intro c hc
        simp at hc
        rcases hc with hc|rfl
        · exact hcs c (Array.mem_toList_iff.mpr hc)
        · have hmem : historicClauseMap cl∈f :=
            scan_preserves_old hs1 _ (by simp [oldClauses])
          exact sortedClause_sat hpositive (hsat _ hmem)
    · simp [rawFStep,hi',hstart] at h

theorem rawFLoop_sat {ts v k s t}
    (hi : rawSemInv ts v s)
    (h : forIn [:k] s (fun _ s=>rawFStep ts s)=some t) :
    rawSemInv ts v t := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  exact forInListInv _ _ (rawSemInv ts v)
    (fun _ s t hs ht=>by cases t <;> exact rawFStep_scan_sat hs ht) hi h

#print axioms sortedClause_keep
#print axioms sortedClause_sat
#print axioms rawFLoop_sat

theorem bytes_size (w : Word) : (wordBytes w).size=w.length := by
  change ((w.map (fun b=>if b then (1:UInt8) else 0)).toArray).size=w.length
  simp

theorem bytes_get (w : Word) (i : Nat) (hi:i<w.length) :
    (wordBytes w)[i]! = if w[i] then (1:UInt8) else 0 := by
  have hp:i<(wordBytes w).size := by simpa [bytes_size] using hi
  rw [getElem!_pos (wordBytes w) i hp,ByteArray.getElem_eq_getElem_data]
  simp [wordBytes]

theorem token_round (a b c : Bool) :
    tokenBits (4*(if a then (1:UInt8) else 0).toNat+
      2*(if b then (1:UInt8) else 0).toNat+
      (if c then (1:UInt8) else 0).toNat)=[a,b,c] := by
  cases a <;> cases b <;> cases c <;> decide

theorem tokStep_word {w : Word} {i : Nat} {s : TokState} (hi:3*i+2<w.length) :
    ∃ t, tokStep (wordBytes w) i s=some (.yield t) ∧ t.fst=none ∧
    t.snd.toList.flatMap tokenBits=
      s.snd.toList.flatMap tokenBits ++ [w[3*i],w[3*i+1],w[3*i+2]] := by
  have h0:3*i<w.length := by omega
  have h1:3*i+1<w.length := by omega
  unfold tokStep
  rw [bytes_get w _ h0,bytes_get w _ h1,bytes_get w _ hi]
  have hb : ¬max (if w[3*i] then (1:UInt8) else 0)
      (max (if w[3*i+1] then (1:UInt8) else 0) (if w[3*i+2] then (1:UInt8) else 0))>1 := by
    generalize w[3*i]=a
    generalize w[3*i+1]=b
    generalize w[3*i+2]=c
    cases a <;> cases b <;> cases c <;> decide
  simp only [if_neg hb]
  refine ⟨_,rfl,rfl,?_⟩
  simp [Array.toList_push,List.flatMap_append,token_round]

theorem tokLoop_word {w : Word} {i k : Nat} {s t : TokState}
    (hp:s.snd.toList.flatMap tokenBits=w.take (3*i))
    (hb:3*(i+k)≤w.length)
    (h:forIn (List.range' i k) s (tokStep (wordBytes w))=some t) :
    t.snd.toList.flatMap tokenBits=w.take (3*(i+k)) := by
  induction k generalizing i s with
  | zero =>
    simp at h
    subst t
    simpa using hp
  | succ k ih =>
    rw [List.range'_succ,List.forIn_cons] at h
    obtain ⟨out,hout,hflag,hbits⟩:=tokStep_word (w:=w) (i:=i) (s:=s) (by omega)
    simp [hout] at h
    have hprefix : out.snd.toList.flatMap tokenBits = w.take (3*(i+1)) := by
      rw [hbits,hp]
      have h0:3*i<w.length := by omega
      have h1:3*i+1<w.length := by omega
      have h2:3*i+2<w.length := by omega
      calc
        w.take (3*i) ++ [w[3*i],w[3*i+1],w[3*i+2]] =
            ((w.take (3*i) ++ [w[3*i]]) ++ [w[3*i+1]]) ++ [w[3*i+2]] := by simp only [List.append_assoc]; rfl
        _ = (w.take (3*i+1) ++ [w[3*i+1]]) ++ [w[3*i+2]] := by rw [←List.take_succ_eq_append_getElem h0]
        _ = w.take (3*i+2) ++ [w[3*i+2]] := by rw [←List.take_succ_eq_append_getElem h1]
        _ = w.take (3*(i+1)) := by rw [←List.take_succ_eq_append_getElem h2]; congr 1 <;> omega
    have hh:=ih (i:=i+1) hprefix (by omega) h
    simpa [show 3*(i+1+k)=3*(i+(k+1)) by omega] using hh

theorem tokenizer_rebuild {w : Word} {k : Nat} {out : TokState}
    (hsize : w.length=3*k+1) (hmark:w[3*k]?=some true)
    (h : forIn [:k] (⟨none,#[]⟩ : TokState) (tokStep (wordBytes w))=some out) :
    remaining out.snd 0=w := by
  rw [Std.Range.forIn_eq_forIn_range'] at h
  simp at h
  have hp:=tokLoop_word (w:=w) (i:=0) (k:=k) (s:= (⟨none,#[]⟩ : TokState))
      (by simp) (by omega) h
  simp at hp
  unfold remaining
  simp [hp]
  have hh:=List.take_add_one (l:=w) (i:=3*k)
  rw [hmark] at hh
  change List.take (3*k+1) w=List.take (3*k) w ++ [true] at hh
  rw [←hh]
  rw [←hsize]
  simp

#print axioms tokLoop_word
#print axioms tokenizer_rebuild

theorem parser_historic_sat {w C n f v}
    (hp : parseRaw (wordBytes w)=some (C,n))
    (hscan : RawParser.scan w (.outside [])=some f) (hsat : HistoricSat v f) :
    SatCNF v (C.toList.map Array.toList) := by
  rw [parseRaw_factored] at hp
  unfold parseRawFactored at hp
  split at hp
  · contradiction
  · rename_i hguard
    have hg : (w.length≠0 ∧ (wordBytes w)[(wordBytes w).size-1]! = 1) ∧
        ((wordBytes w).size-1)%3=0 := by
      simpa [bytes_size,not_or] using hguard
    let k:=((wordBytes w).size-1)/3
    have hsize : w.length=3*k+1 := by
      have hmod:=Nat.mod_add_div ((wordBytes w).size-1) 3
      simp only [hg.2,Nat.zero_add] at hmod
      have hk : 3*k=(wordBytes w).size-1 := by simpa [k] using hmod
      rw [hk,bytes_size]
      omega
    have hmark : w[3*k]?=some true := by
      have hi:3*k<w.length := by omega
      have hm := hg.1.2
      have hidx : (wordBytes w).size-1=3*k := by rw [bytes_size,hsize]; omega
      rw [hidx,bytes_get w _ hi] at hm
      cases hbit:w[3*k]
      · simp [hbit] at hm
      · exact List.getElem?_eq_some_iff.mpr ⟨hi,hbit⟩
    obtain ⟨out,hout,h⟩:=Option.bind_eq_some_iff.mp hp
    have hf := tokLoop_flag rfl hout
    rw [hf] at h
    dsimp only at h
    have hw:remaining out.snd 0=w := tokenizer_rebuild hsize hmark hout
    obtain ⟨res,hres,h⟩:=Option.bind_eq_some_iff.mp h
    have hi : rawSemInv out.snd v (⟨none,#[],0,0⟩ : RawFState) :=
      ⟨rfl,⟨[],f,by simpa [TokScan,hw] using hscan,hsat⟩,by simp⟩
    obtain ⟨hflag,_,hcnf⟩:=rawFLoop_sat hi hres
    rw [hflag] at h
    simp at h
    intro c hc
    obtain ⟨a,ha,rfl⟩:=List.mem_map.mp hc
    exact hcnf a (by simpa [h.1] using ha)

def markedValuation (bits : ATG.PaperII.Word) (j : Nat) : Bool :=
  bits[j-1]?.getD false

theorem semanticVerify_historic {f bits} (h : semanticVerify f bits=true) :
    HistoricSat (markedValuation bits) f := by
  unfold semanticVerify at h
  have hall : f.all (fun c=>c.any (litTrue bits))=true := by simpa using (Bool.and_eq_true_iff.mp h).2
  intro c hc
  obtain ⟨l,hl,hv⟩:=List.any_eq_true.mp (List.all_eq_true.mp hall c hc)
  refine ⟨l,hl,?_⟩
  unfold litTrue at hv
  cases he:bits[l.zeroBasedName]? with
  | none => simp [he] at hv
  | some b =>
    simp [he] at hv
    simpa [markedValuation,he] using hv

/-- Actual R2545 accepted EF word excludes the archived historical
    RawParser.verify on the same literal marked Boolean formula. -/
theorem original_EF_excludes_historicalVal {F a : ATG.PaperII.Word} {proof : ByteArray} {ans : EFResult}
    (h : checkEF (wordBytes F) proof=some ans) :
    RawParser.verify F a=false := by
  cases hv:RawParser.verify F a
  · rfl
  · obtain ⟨bits,ha,f,hF,hsem⟩:=(RawParser.verify_iff F a).mp hv
    obtain ⟨cs,n,hparse,hneg⟩:=checkEF_accepted_unsat h
    have hscan : RawParser.scan F (.outside [])=some f := by
      rw [←hF]
      exact RawParser.scan_encoding f
    exact False.elim (hneg _ (parser_historic_sat hparse hscan (semanticVerify_historic hsem)))

#print axioms parser_historic_sat
#print axioms semanticVerify_historic
#print axioms original_EF_excludes_historicalVal

def historicEF (F : ATG.PaperII.Word) (proof : ByteArray) : Bool :=
  (checkEF (wordBytes F) proof).isSome

theorem historical_open_sound (F a : ATG.PaperII.Word) (proof : ByteArray)
    (h : historicEF F proof=true) : RawParser.verify F a=false := by
  unfold historicEF at h
  cases he:checkEF (wordBytes F) proof with
  | none => simp [he] at h
  | some ans => exact original_EF_excludes_historicalVal he

#print axioms historical_open_sound
end EFNative2545
