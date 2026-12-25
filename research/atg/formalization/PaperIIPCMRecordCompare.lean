import PaperIIPCMDecisionCounter

/-! Actual native lexicographic comparison of dynamically sized supplied
binary fields. The first field is physically loaded and rewound, then
the machine compares the second field, terminating on first mismatch.
The comparison is later combined with exact equal-width validation to
implement capped binary destinations and rank-row numeric comparison. -/
namespace ATG.PaperII.PCMRecordCompare
open PaperI.Native PCMEnum PCMClocked PCMKernelClosure PCMDecisionCounter
open PCMCutoff (iter iter_add)

def lexLE : Word→Word→Bool
  | [],_=>true
  | _::_,[]=>false
  | a::A,b::B=>if a=b then lexLE A B else !a && b

def lexPair (w : Word) : Bool:=lexLE (left w) (right w)
open PCMRight (set_same set_same_option bit_at wall_at header_none header_prefix header_delimiter)

def action (s a w : Nat) : Action :=
  if s=0 then
    if a=0 then ⟨0,2,0,2⟩
    else if a=2 then ⟨0,2,1,2⟩
    else if a=1 then ⟨1,2,w,0⟩
    else ⟨4,1,w,1⟩
  else if s=1 then
    if w=0 then ⟨2,1,w,2⟩
    else if a=3 then ⟨4,1,w,1⟩
    else ⟨1,2,a,0⟩
  else if s=2 then
    if w=0 then ⟨3,1,w,0⟩
    else ⟨2,1,w,2⟩
  else if w=0 then
    ⟨4,1,w,1⟩
  else if a=w then ⟨3,2,w,0⟩ else ⟨if w=1 ∧ a=2 then 4 else 5,1,w,1⟩

def spec : PCMDecisionCounter.Spec where
  q := 4
  action := action
  pos := by decide
  legal := by
    intro s a w hs ha hw
    have hss : s=0 ∨ s=1 ∨ s=2 ∨ s=3 := by omega
    have haa : a=0 ∨ a=1 ∨ a=2 ∨ a=3 := by omega
    have hww : w=0 ∨ w=1 ∨ w=2 := by omega
    rcases hss with rfl|rfl|rfl|rfl <;> rcases haa with rfl|rfl|rfl|rfl <;>
      rcases hww with rfl|rfl|rfl <;> decide

def trit (b : Bool) : Nat := bitNat b+1

def marks (T n : Nat) : List Nat :=
  (List.range (T+1)).map fun j => if 0<j ∧ j≤n then 1 else 0

def data (T n k : Nat) (A : Word) : List Nat :=
  (List.range (T+1)).map fun j =>
    if j=0 then 0 else if j≤n-k then 1 else if j≤n then trit (A.getD (n-j) false) else 0

theorem marks_read (T n j : Nat) (hj:j≤T) :
    (marks T n).getD j 0=(if 0<j ∧ j≤n then 1 else 0) := by
  simp [marks,List.getD_eq_getElem?_getD,List.getElem?_range (by omega : j<T+1)]

theorem data_read (T n k j : Nat) (A : Word) (hj:j≤T) :
    (data T n k A).getD j 0=
      if j=0 then 0 else if j≤n-k then 1 else if j≤n then trit (A.getD (n-j) false) else 0 := by
  simp [data,List.getD_eq_getElem?_getD,List.getElem?_range (by omega : j<T+1)]

theorem marks_zero (T : Nat) : marks T 0=List.replicate (T+1) 0 := by
  apply List.ext_getElem
  · simp [marks]
  · intro i hi hj
    simp [marks]
    omega

theorem marks_push (T n : Nat) : (marks T n).set (n+1) 1=marks T (n+1) := by
  apply List.ext_getElem
  · simp [marks]
  · intro i hi hj
    by_cases he : i=n+1
    · subst i; simp [marks]
    · simp [marks,show n+1≠i by omega,show (i≤n)↔i≤n+1 by omega]

theorem data_zero (T n : Nat) (A : Word) : data T n 0 A=marks T n := by
  apply List.ext_getElem
  · simp [data,marks]
  · intro i hi hj
    by_cases h0 : i=0
    · simp [data,marks,h0]
    · simp [data,marks,h0,show 0 < i by omega]
      split <;> simp_all

theorem data_write (T n k : Nat) (A : Word) (hk:k<n) :
    (data T n k A).set (n-k) (trit (A.getD k false))=data T n (k+1) A := by
  apply List.ext_getElem
  · simp [data]
  · intro j hj h'
    by_cases he : j=n-k
    · subst j
      simp [data,show n-k≠0 by omega,show ¬n-k≤n-(k+1) by omega,
        show n-k≤n by omega,show n-(n-k)=k by omega]
    · simp [data,show n-k≠j by omega,show (j≤n-k)↔j≤n-(k+1) by omega]

theorem start (F : Word) (T : Nat) :
    step .decision (some (code spec)) F (cfg T 0 0 0 (List.replicate (T+1) 0)) =
      cfg T 0 1 1 (marks T 0) := by
  rw [step_live _ _ _ _ _ _ _ (by decide) (by simp)]
  simp [spec,action,inputSymbol,moveInput,moveHead,marks_zero,List.replicate_succ]

theorem push (F : Word) (T i : Nat) (hi:i<F.length) (hb:F[i]=true) (hT:i<T) :
    step .decision (some (code spec)) F (cfg T 0 (i+1) (i+1) (marks T i)) =
      cfg T 0 (i+2) (i+2) (marks T (i+1)) := by
  have hw : (marks T i).getD (i+1) 0=0 := by rw [marks_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw,bit_at F i hi,hb]
  simp [spec,action,bitNat,moveInput,moveHead,marks_push,
    Nat.min_eq_right (show i+1≤F.length by omega)]

theorem delimiter (F : Word) (T i : Nat) (hi:i<F.length) (hb:F[i]=false) (hT:i<T) :
    step .decision (some (code spec)) F (cfg T 0 (i+1) (i+1) (marks T i)) =
      cfg T 1 (i+2) i (marks T i) := by
  have hw : (marks T i).getD (i+1) 0=0 := by rw [marks_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),bit_at F i hi,hb]
  simp [spec,action,bitNat,moveInput,moveHead,Nat.min_eq_right (show i+1≤F.length by omega)]

theorem header_scan (F : Word) (T i : Nat) (hi:i≤F.length) (hT:i≤T)
    (h : ∀ j : Nat, j < i → F.getD j false=true) :
    iter (step .decision (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0)) (i+1) =
      cfg T 0 (i+1) (i+1) (marks T i) := by
  induction i with
  | zero => simpa [iter] using start F T
  | succ i ih =>
    rw [iter,ih (by omega) (by omega) (fun j hj => h j (by omega))]
    apply push F T i (by omega) _ (by omega)
    have hi' : i<F.length := by omega
    simpa [List.getD_eq_getElem?_getD,hi'] using h i (by omega)

theorem missing (F : Word) (T : Nat) (hT:F.length<T) :
    step .decision (some (code spec)) F (cfg T 0 (F.length+1) (F.length+1) (marks T F.length)) =
      cfg T 4 (F.length+1) (F.length+1) (marks T F.length) := by
  have hw : (marks T F.length).getD (F.length+1) 0=0 := by rw [marks_read _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),wall_at]
  simp [spec,action,moveInput,moveHead]

theorem read_data (F : Word) (T p n k : Nat) (A : Word)
    (hp:p+k<F.length) (hn:k<n) (hT:n≤T)
    (he : F[p+k]=A.getD k false) :
    step .decision (some (code spec)) F (cfg T 1 (p+k+1) (n-k) (data T n k A)) =
      cfg T 1 (p+k+2) (n-(k+1)) (data T n (k+1) A) := by
  have hw : (data T n k A).getD (n-k) 0=1 := by
    rw [data_read _ _ _ _ _ (by omega)]
    simp [show n-k≠0 by omega]
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw,bit_at F (p+k) hp,he]
  have hset := data_write T n k A hn
  cases hb : A.getD k false
  · rw [hb] at hset
    simp [spec,action,bitNat,moveInput,moveHead,trit] at hset ⊢
    rw [hset]
    simp [Nat.min_eq_right (show p+k+1≤F.length by omega),show n-k-1=n-(k+1) by omega]
  · rw [hb] at hset
    simp [spec,action,bitNat,moveInput,moveHead,trit] at hset ⊢
    rw [hset]
    simp [Nat.min_eq_right (show p+k+1≤F.length by omega),show n-k-1=n-(k+1) by omega]

theorem read_run (F : Word) (T p n k : Nat) (A : Word)
    (hk:k≤n) (hp:p+k≤F.length) (hT:n≤T)
    (hA : ∀ j, j<k → F.getD (p+j) false=A.getD j false) :
    iter (step .decision (some (code spec)) F) (cfg T 1 (p+1) n (marks T n)) k =
      cfg T 1 (p+k+1) (n-k) (data T n k A) := by
  induction k with
  | zero => simp [iter,data_zero]
  | succ k ih =>
    rw [iter,ih (by omega) (by omega) (fun j hj => hA j (by omega))]
    have hl : p+k<F.length := by omega
    apply read_data _ _ _ _ _ _ hl (by omega) hT
    simpa [List.getD_eq_getElem?_getD,hl] using hA k (by omega)

theorem truncated (F : Word) (T n k : Nat) (A : Word) (hn:k<n) (hT:n≤T) :
    step .decision (some (code spec)) F (cfg T 1 (F.length+1) (n-k) (data T n k A)) =
      cfg T 4 (F.length+1) (n-k) (data T n k A) := by
  have hw : (data T n k A).getD (n-k) 0=1 := by
    rw [data_read _ _ _ _ _ (by omega)]
    simp [show n-k≠0 by omega]
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),wall_at]
  simp [spec,action,moveInput,moveHead,show (data T n k A)[n-k]?.getD 0=1 from hw]
  have hset : (data T n k A).set (n-k) 1=data T n k A := by rw [←hw,set_same]
  rw [hset]

theorem rewind_start (F : Word) (T p n : Nat) (A : Word) (hp:p≤F.length) :
    step .decision (some (code spec)) F (cfg T 1 (p+1) 0 (data T n n A))=
      cfg T 2 (p+1) 1 (data T n n A) := by
  have hw : (data T n n A).getD 0 0=0 := by rw [data_read _ _ _ _ _ (by omega)]; simp
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw]
  have hset : (data T n n A).set 0 0=data T n n A := by
    have h := set_same (data T n n A) 0
    simpa only [hw] using h
  simp [spec,action,moveInput,moveHead,hset,Nat.min_eq_right hp]

theorem rewind_step (F : Word) (T p n j : Nat) (A : Word)
    (hp:p≤F.length) (hj:0<j) (hn:j≤n) (hT:n≤T) :
    step .decision (some (code spec)) F (cfg T 2 (p+1) j (data T n n A))=
      cfg T 2 (p+1) (j+1) (data T n n A) := by
  have hw : (data T n n A).getD j 0=trit (A.getD (n-j) false) := by
    rw [data_read _ _ _ _ _ (by omega)]
    simp [show j≠0 by omega,hn]
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; cases A.getD (n-j) false <;> decide),hw]
  have hset : (data T n n A).set j (trit (A.getD (n-j) false))=data T n n A := by rw [←hw,set_same]
  cases hb : A.getD (n-j) false
  · rw [hb] at hset
    simp [spec,action,trit,bitNat,moveInput,moveHead,Nat.min_eq_right hp] at hset ⊢
    rw [hset]
  · rw [hb] at hset
    simp [spec,action,trit,bitNat,moveInput,moveHead,Nat.min_eq_right hp] at hset ⊢
    rw [hset]

theorem rewind_run (F : Word) (T p n k : Nat) (A : Word)
    (hp:p≤F.length) (hk:k≤n) (hT:n≤T) :
    iter (step .decision (some (code spec)) F) (cfg T 2 (p+1) 1 (data T n n A)) k =
      cfg T 2 (p+1) (k+1) (data T n n A) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [iter,ih (by omega)]
    exact rewind_step F T p n (k+1) A hp (by omega) (by omega) hT

theorem rewind_end (F : Word) (T p n : Nat) (A : Word) (hp:p≤F.length) (hT:n<T) :
    step .decision (some (code spec)) F (cfg T 2 (p+1) (n+1) (data T n n A))=
      cfg T 3 (p+1) n (data T n n A) := by
  have hw : (data T n n A).getD (n+1) 0=0 := by
    rw [data_read _ _ _ _ _ (by omega)]
    simp
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw]
  have hset : (data T n n A).set (n+1) 0=data T n n A := by rw [←hw,set_same]
  simp [spec,action,moveInput,moveHead,hset,Nat.min_eq_right hp]

theorem stored_bit (T n k : Nat) (A : Word) (hk:k<n) (hT:n≤T) (hA:A.length=n) :
    (data T n n A).getD (n-k) 0=trit (A.getD k false) := by
  rw [data_read _ _ _ _ _ (by omega)]
  simp [show n-k≠0 by omega,show n-k≤n by omega,show n-(n-k)=k by omega,
    ]

theorem suffix_bit (F B : Word) (p k : Nat) (hp:p≤F.length) (hB:F.drop p=B) (hk:k<B.length) :
    inputSymbol F (p+k+1)=trit B[k] := by
  have hlen : B.length=F.length-p := by rw [←hB]; simp
  have hpk : p+k<F.length := by omega
  have he : B[k]=F[p+k] := by subst B; simp [List.getElem_drop]
  rw [bit_at F (p+k) hpk,he,trit]

theorem compare_step_equal (F A B : Word) (T p n k : Nat)
    (hA:A.length=n) (hp:p≤F.length) (hB:F.drop p=B)
    (hk:k<n) (hb:k<B.length) (hT:n≤T)
    (he : A.getD k false=B[k]) :
    step .decision (some (code spec)) F (cfg T 3 (p+k+1) (n-k) (data T n n A)) =
      cfg T 3 (p+(k+1)+1) (n-(k+1)) (data T n n A) := by
  have hw := stored_bit T n k A hk hT hA
  have ha := suffix_bit F B p k hp hB hb
  have hlen : B.length=F.length-p := by rw [←hB]; simp
  have hset : (data T n n A).set (n-k) (trit (A.getD k false))=data T n n A := by
    have h := set_same (data T n n A) (n-k)
    rw [hw] at h
    exact h
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; cases A.getD k false <;> decide),hw,ha,←he]
  cases hx : A.getD k false
  all_goals rw [hx] at hset
  all_goals simp [spec,action,trit,bitNat,moveInput,moveHead,
      Nat.min_eq_right (show p+k+1≤F.length by omega),show n-k-1=n-(k+1) by omega] at hset ⊢
  all_goals rw [hset,show p+k+1+1=p+(k+1)+1 by omega]

theorem compare_step_unequal (F A B : Word) (T p n k : Nat)
    (hA:A.length=n) (hp:p≤F.length) (hB:F.drop p=B)
    (hk:k<n) (hb:k<B.length) (hT:n≤T)
    (he : A.getD k false≠B[k]) :
    step .decision (some (code spec)) F (cfg T 3 (p+k+1) (n-k) (data T n n A)) =
      cfg T (if !A.getD k false && B[k] then 4 else 5) (p+k+1) (n-k) (data T n n A) := by
  have hw := stored_bit T n k A hk hT hA
  have ha := suffix_bit F B p k hp hB hb
  have hlen : B.length=F.length-p := by rw [←hB]; simp
  have hset : (data T n n A).set (n-k) (trit (A.getD k false))=data T n n A := by
    have h := set_same (data T n n A) (n-k)
    rw [hw] at h
    exact h
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; cases A.getD k false <;> decide),hw,ha]
  cases hx : A.getD k false <;> cases hy : B[k]
  all_goals rw [hx,hy] at he
  all_goals try contradiction
  all_goals rw [hx] at hset
  all_goals simp [spec,action,trit,bitNat,moveInput,moveHead,Nat.min_eq_right (show p+k≤F.length by omega)] at hset ⊢
  all_goals rw [hset]

theorem compare_end_A (F A B : Word) (T p n : Nat)
    (hp:p≤F.length) (hB:F.drop p=B) (hb:n≤B.length) :
    step .decision (some (code spec)) F (cfg T 3 (p+n+1) 0 (data T n n A)) =
      cfg T 4 (p+n+1) 0 (data T n n A) := by
  have hw : (data T n n A).getD 0 0=0 := by rw [data_read _ _ _ _ _ (by omega)]; simp
  have hset : (data T n n A).set 0 0=data T n n A := by
    have h := set_same (data T n n A) 0
    simpa only [hw] using h
  have hlen : B.length=F.length-p := by rw [←hB]; simp
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; decide),hw]
  simp [spec,action,moveInput,moveHead,Nat.min_eq_right (show p+n≤F.length by omega),hset]

theorem compare_end_B (F A B : Word) (T p n k : Nat)
    (hA:A.length=n) (hp:p≤F.length) (hB:F.drop p=B)
    (hk:k<n) (he:k=B.length) (hT:n≤T) :
    step .decision (some (code spec)) F (cfg T 3 (p+k+1) (n-k) (data T n n A)) =
      cfg T 5 (p+k+1) (n-k) (data T n n A) := by
  have hw := stored_bit T n k A hk hT hA
  have hlen : B.length=F.length-p := by rw [←hB]; simp
  have hwall : p+k+1=F.length+1 := by omega
  have hset : (data T n n A).set (n-k) (trit (A.getD k false))=data T n n A := by
    have h := set_same (data T n n A) (n-k)
    rw [hw] at h
    exact h
  rw [step_live _ _ _ _ _ _ _ (by decide) (by rw [hw]; cases A.getD k false <;> decide),hw,hwall,wall_at]
  cases hx : A.getD k false
  all_goals rw [hx] at hset
  all_goals simp [spec,action,trit,bitNat,moveInput,moveHead] at hset ⊢
  all_goals rw [hset]

theorem compare_run (F A B : Word) (T p n k : Nat)
    (hA:A.length=n) (hp:p≤F.length) (hB:F.drop p=B)
    (hk:k≤n) (hb:k≤B.length) (hT:n≤T) :
    ∃ t h j, t≤n-k+1 ∧
      iter (step .decision (some (code spec)) F) (cfg T 3 (p+k+1) (n-k) (data T n n A)) t =
        cfg T (if lexLE (A.drop k) (B.drop k) then 4 else 5) h j (data T n n A) := by
  generalize hd : n-k = d
  induction d using Nat.strongRecOn generalizing k with
  | ind d ih =>
    rw [←hd]
    by_cases hn:k=n
    · subst k
      refine ⟨1,p+n+1,0,by omega,?_⟩
      have he:A.drop n=[]:=by rw [←hA,List.drop_length]
      simp [iter,compare_end_A F A B T p n hp hB hb,he,lexLE]
    · have hk':k<n:=by omega
      by_cases he:k=B.length
      · refine ⟨1,p+k+1,n-k,by omega,?_⟩
        have hnil:B.drop k=[]:=by rw [he,List.drop_length]
        rw [hnil,List.drop_eq_getElem_cons (l:=A) (by omega : k<A.length)]
        simp [iter,compare_end_B F A B T p n k hA hp hB hk' he hT,lexLE]
      · have hb':k<B.length:=by omega
        have ha:A.drop k=A[k]::A.drop (k+1):=List.drop_eq_getElem_cons (by omega)
        have hb'':B.drop k=B[k]::B.drop (k+1):=List.drop_eq_getElem_cons hb'
        have hdA:A.getD k false=A[k]:=by simp [List.getD_eq_getElem?_getD,show k<A.length by omega]
        by_cases hbit:A.getD k false=B[k]
        · obtain ⟨t,h,j,ht,hrec⟩:=ih (n-(k+1)) (by omega) (k+1) (by omega) (by omega) rfl
          have hbit':A[k]=B[k]:=hdA.symm.trans hbit
          have heq:lexLE (A.drop k) (B.drop k)=lexLE (A.drop (k+1)) (B.drop (k+1)):=by
            rw [ha,hb'',lexLE,if_pos hbit']
          refine ⟨t+1,h,j,by omega,?_⟩
          rw [show t+1=1+t by omega,iter_add]
          simp only [iter]
          rw [compare_step_equal F A B T p n k hA hp hB hk' hb' hT hbit,hrec,heq]
        · refine ⟨1,p+k+1,n-k,by omega,?_⟩
          have hbit':A[k]≠B[k]:=by rwa [hdA] at hbit
          rw [ha,hb'',lexLE,if_neg hbit',←hdA]
          simp [iter,compare_step_unequal F A B T p n k hA hp hB hk' hb' hT hbit]

theorem field_bit (n : Nat) (tail : Word) (j : Nat) (hj:j<n) :
    (List.replicate n true ++ false::tail).getD (n+1+j) false=(tail.take n).getD j false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp; omega : (List.replicate n true).length≤n+1+j),
    show n+1+j-n=j+1 by omega,hj]

theorem tail_bit (n : Nat) (tail : Word) (j : Nat) :
    (List.replicate n true ++ false::tail).getD (n+1+j) false=tail.getD j false := by
  simp [List.getD_eq_getElem?_getD,List.getElem?_append_right (by simp; omega : (List.replicate n true).length≤n+1+j),
    show n+1+j-n=j+1 by omega]

theorem good_run (n : Nat) (tail : Word) (T : Nat) (hn:n≤tail.length)
    (hT : (List.replicate n true ++ false::tail).length<T) :
    let F := List.replicate n true ++ false::tail
    ∃ t h j, t≤4*n+5 ∧
      iter (step .decision (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0)) t =
        cfg T (if lexLE (tail.take n) (tail.drop n) then 4 else 5) h j (data T n n (tail.take n)) := by
  intro F
  change F.length<T at hT
  let A := tail.take n
  let B := tail.drop n
  let f := step .decision (some (code spec)) F
  have hlen : F.length=n+1+tail.length := by simp [F]; omega
  have hA : A.length=n := by simp [A,hn]
  have hp : 2*n+1≤F.length := by omega
  have hB : F.drop (2*n+1)=B := by
    simp [F,B,List.drop_append,show 2*n+1-n=n+1 by omega,show n-(2*n+1)=0 by omega]
  have hpre := header_scan F T n (by omega) (by omega) (header_prefix n tail)
  have hd := delimiter F T n (by omega) (header_delimiter n tail) (by omega)
  have hread := read_run F T (n+1) n n A (by omega) (by omega) (by omega) (field_bit n tail)
  have hfirst : iter f (cfg T 0 0 0 (List.replicate (T+1) 0)) (2*n+2) =
      cfg T 1 (2*n+2) 0 (data T n n A) := by
    rw [show 2*n+2=(n+1)+1+n by omega,iter_add,iter_add,hpre]
    rw [show iter f (cfg T 0 (n+1) (n+1) (marks T n)) 1=cfg T 1 (n+2) n (marks T n) from hd]
    simpa [f,show n+1+1=n+2 by omega,show n+2+n=2*n+2 by omega,show n+1+n+1=2*n+2 by omega] using hread
  have hstart := rewind_start F T (2*n+1) n A hp
  have hrw := rewind_run F T (2*n+1) n n A hp (by omega) (by omega)
  have hend := rewind_end F T (2*n+1) n A hp (by omega)
  have hsecond : iter f (cfg T 1 (2*n+2) 0 (data T n n A)) (n+2) =
      cfg T 3 (2*n+2) n (data T n n A) := by
    rw [show n+2=1+n+1 by omega,iter_add,iter_add]
    rw [show iter f (cfg T 1 (2*n+2) 0 (data T n n A)) 1=
      cfg T 2 (2*n+2) 1 (data T n n A) from hstart]
    have hrw' : iter f (cfg T 2 (2*n+2) 1 (data T n n A)) n =
        cfg T 2 (2*n+2) (n+1) (data T n n A) := hrw
    rw [hrw']
    exact hend
  obtain ⟨t,h,j,ht,hcmp⟩ := compare_run F A B T (2*n+1) n 0 hA hp hB (by omega) (by omega) (by omega)
  have hcmp' : iter f (cfg T 3 (2*n+2) n (data T n n A)) t =
      cfg T (if lexLE A B then 4 else 5) h j (data T n n A) := by
    simpa [f] using hcmp
  refine ⟨(2*n+2)+(n+2)+t,h,j,by omega,?_⟩
  rw [iter_add f _ ((2*n+2)+(n+2)) t,iter_add f _ (2*n+2) (n+2),hfirst,hsecond,hcmp']

theorem truncated_run (n : Nat) (tail : Word) (T : Nat) (hn:tail.length<n)
    (hT : (List.replicate n true ++ false::tail).length<T) :
    let F := List.replicate n true ++ false::tail
    iter (step .decision (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0)) (F.length+2) =
      cfg T 4 (F.length+1) (n-tail.length) (data T n tail.length tail) := by
  intro F
  change F.length<T at hT
  let f := step .decision (some (code spec)) F
  have hlen : F.length=n+1+tail.length := by simp [F]; omega
  have hpre := header_scan F T n (by omega) (by omega) (header_prefix n tail)
  have hd := delimiter F T n (by omega) (header_delimiter n tail) (by omega)
  have hread := read_run F T (n+1) n tail.length tail (by omega) (by omega) (by omega)
    (fun j _ => tail_bit n tail j)
  have hread' : iter f (cfg T 1 (n+2) n (marks T n)) tail.length =
      cfg T 1 (F.length+1) (n-tail.length) (data T n tail.length tail) := by
    simpa [f,hlen] using hread
  have hend := truncated F T n tail.length tail hn (by omega)
  change iter f _ _ = _
  rw [show F.length+2=(n+1)+1+tail.length+1 by omega,iter_add,iter_add,iter_add,hpre,
    show iter f (cfg T 0 (n+1) (n+1) (marks T n)) 1=cfg T 1 (n+2) n (marks T n) from hd,hread']
  exact hend

theorem missing_run (F : Word) (T : Nat) (h : RawParser.readUnaryHeader F=none) (hT:F.length<T) :
    iter (step .decision (some (code spec)) F) (cfg T 0 0 0 (List.replicate (T+1) 0)) (F.length+2) =
      cfg T 4 (F.length+1) (F.length+1) (marks T F.length) := by
  rw [iter,header_scan F T F.length (by omega) (by omega) (header_none F h),missing _ _ hT]

theorem lex_semantics (F : Word) :
    lexPair F = match RawParser.readUnaryHeader F with
      | none => true
      | some (n,tail) => if n≤tail.length then lexLE (tail.take n) (tail.drop n) else true := by
  unfold lexPair
  rw [PCMLeft.left_semantics,PCMRight.right_semantics]
  cases h : RawParser.readUnaryHeader F with
  | none => rfl
  | some p => obtain ⟨n,tail⟩ := p; simp; split <;> simp_all [lexLE]

theorem lex_rep : BRep lexPair := by
  refine ⟨routine spec 1,fun F => ?_⟩
  rw [lex_semantics]
  let T := (F.length+2)^2
  have hT : F.length<T := by dsimp [T]; rw [pow_two]; simp only [Nat.add_mul,Nat.mul_add]; omega
  cases hh : RawParser.readUnaryHeader F with
  | none =>
    apply routine_correct spec 1 F (F.length+2) (F.length+1) (F.length+1) (marks T F.length) true
    · rw [show 1+1=2 by decide,pow_two]; exact Nat.le_mul_self _
    · exact missing_run F T hh hT
  | some p =>
    obtain ⟨n,tail⟩ := p
    have hF : F=List.replicate n true ++ false::tail := by
      simpa [List.append_assoc] using (RawParser.readUnaryHeader_iff _ _ _).mp hh
    have hT' : (List.replicate n true ++ false::tail).length<T := by rw [←hF]; exact hT
    by_cases hn : n≤tail.length
    · simp only [if_pos hn]
      change decisionValue (routine spec 1) (mark F)=(lexLE (tail.take n) (tail.drop n))
      obtain ⟨t,h,j,ht,hr⟩ := good_run n tail T hn hT'
      rw [←hF] at hr
      apply routine_correct spec 1 F t h j (data T n n (tail.take n)) (lexLE (tail.take n) (tail.drop n))
      · have hlen : F.length=n+1+tail.length := by rw [hF]; simp; omega
        rw [show 1+1=2 by decide,pow_two]
        simp only [Nat.add_mul,Nat.mul_add]
        omega
      · simpa [spec] using hr
    · simp only [if_neg hn]
      change decisionValue (routine spec 1) (mark F)=true
      apply routine_correct spec 1 F (F.length+2) (F.length+1) (n-tail.length) (data T n tail.length tail) true
      · rw [show 1+1=2 by decide,pow_two]; exact Nat.le_mul_self _
      · have hr := truncated_run n tail T (by omega) hT'
        rw [←hF] at hr
        exact hr

end ATG.PaperII.PCMRecordCompare

#print axioms ATG.PaperII.PCMRecordCompare.marks_read
#print axioms ATG.PaperII.PCMRecordCompare.data_read
#print axioms ATG.PaperII.PCMRecordCompare.marks_zero
#print axioms ATG.PaperII.PCMRecordCompare.marks_push
#print axioms ATG.PaperII.PCMRecordCompare.data_zero
#print axioms ATG.PaperII.PCMRecordCompare.data_write
#print axioms ATG.PaperII.PCMRecordCompare.start
#print axioms ATG.PaperII.PCMRecordCompare.push
#print axioms ATG.PaperII.PCMRecordCompare.delimiter
#print axioms ATG.PaperII.PCMRecordCompare.header_scan
#print axioms ATG.PaperII.PCMRecordCompare.missing
#print axioms ATG.PaperII.PCMRecordCompare.read_data
#print axioms ATG.PaperII.PCMRecordCompare.read_run
#print axioms ATG.PaperII.PCMRecordCompare.truncated
#print axioms ATG.PaperII.PCMRecordCompare.rewind_start
#print axioms ATG.PaperII.PCMRecordCompare.rewind_step
#print axioms ATG.PaperII.PCMRecordCompare.rewind_run
#print axioms ATG.PaperII.PCMRecordCompare.rewind_end
#print axioms ATG.PaperII.PCMRecordCompare.stored_bit
#print axioms ATG.PaperII.PCMRecordCompare.suffix_bit
#print axioms ATG.PaperII.PCMRecordCompare.compare_step_equal
#print axioms ATG.PaperII.PCMRecordCompare.compare_step_unequal
#print axioms ATG.PaperII.PCMRecordCompare.compare_end_A
#print axioms ATG.PaperII.PCMRecordCompare.compare_end_B
#print axioms ATG.PaperII.PCMRecordCompare.compare_run
#print axioms ATG.PaperII.PCMRecordCompare.field_bit
#print axioms ATG.PaperII.PCMRecordCompare.tail_bit
#print axioms ATG.PaperII.PCMRecordCompare.good_run
#print axioms ATG.PaperII.PCMRecordCompare.truncated_run
#print axioms ATG.PaperII.PCMRecordCompare.missing_run
#print axioms ATG.PaperII.PCMRecordCompare.lex_semantics
#print axioms ATG.PaperII.PCMRecordCompare.lex_rep
