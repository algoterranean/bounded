import PaperIIPCMListScan
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
namespace ATG.PaperII.PCMListSemantics
open PaperI.Native PCMKernelClosure PCMListScan ConePack

theorem encode_cons (a : Word) (ls : List Word) :
    encode (a::ls)=List.replicate a.length true++[false]++a++encode ls++[true] := by
  rw [encode,←mark_pairRaw,PCMPairFull.pair_raw]
  rfl

def headLang (n m : Nat) (w : Word) : Prop :=
  ∃ ls:List Word,List.replicate n true++w = encode ls++List.replicate m true

def dataLang (n m : Nat) (w : Word) : Prop :=
  ∃ a:Word,a.length=n ∧ ∃ ls:List Word,w=a++encode ls++List.replicate (m+1) true

theorem delimiter_unique (n k : Nat) (u v : Word) :
    List.replicate n true++false::u=List.replicate k true++false::v ↔ n=k ∧ u=v := by
  induction n generalizing k with
  | zero=>cases k <;> simp [List.replicate_succ]
  | succ n ih=>cases k <;> simp [List.replicate_succ,ih]

theorem true_header (n m : Nat) (w : Word) :
    headLang n m (true::w) ↔ headLang (n+1) m w := by
  unfold headLang
  have e:List.replicate n true++true::w=List.replicate (n+1) true++w:=by
    rw [List.replicate_add];simp
  rw [e]

theorem marker_tail (m : Nat) : [true]++List.replicate m true=List.replicate (m+1) true := by
  simp [List.replicate_succ]

theorem marker_tail' (m : Nat) : [true]++List.replicate m true=List.replicate (m+1) true := marker_tail m

theorem false_header (n m : Nat) (w : Word) :
    headLang n m (false::w) ↔ dataLang n m w := by
  constructor
  · rintro ⟨ls,h⟩
    cases ls with
    | nil=>
      have hmem:false∈List.replicate n true++false::w:=by simp
      rw [h] at hmem
      simp [encode] at hmem
    | cons a ls=>
      rw [encode_cons] at h
      have h':
          List.replicate n true++false::w=
            List.replicate a.length true++false::(a++encode ls++List.replicate (m+1) true):=by
        simpa [List.append_assoc,marker_tail] using h
      obtain ⟨hn,hw⟩:=(delimiter_unique n a.length _ _).mp h'
      exact ⟨a,hn.symm,ls,hw⟩
  · rintro ⟨a,ha,ls,rfl⟩
    refine ⟨a::ls,?_⟩
    rw [encode_cons,ha,List.append_assoc]
    simp [List.append_assoc,marker_tail',List.replicate_succ]

theorem zero_data (m : Nat) (w : Word) : dataLang 0 m w ↔ headLang 0 (m+1) w := by
  simp [dataLang,headLang,List.length_eq_zero_iff]

theorem data_cons (n m : Nat) (w : Word) (b : Bool) (hn:0<n) :
    dataLang n m (b::w) ↔ dataLang (n-1) m w := by
  constructor
  · rintro ⟨a,ha,ls,e⟩
    cases a with
    | nil=>simp at ha;omega
    | cons c a=>
      simp only [List.cons_append,List.cons.injEq] at e
      exact ⟨a,by simp at ha;omega,ls,e.2⟩
  · rintro ⟨a,ha,ls,rfl⟩
    exact ⟨b::a,by simp;omega,ls,rfl⟩

theorem header_nil (n m : Nat) : headLang n m [] ↔ n=m+1 := by
  constructor
  · rintro ⟨ls,h⟩
    cases ls with
    | nil=>
      have eq:=congrArg List.length h
      simp [encode] at eq
      omega
    | cons a ls=>
      have hmem:false∈encode (a::ls)++List.replicate m true:=by rw [encode_cons];simp
      rw [←h] at hmem
      simp at hmem
  · intro h
    exact ⟨[],by simp [encode,h,List.replicate_succ]⟩

theorem data_nil (n m : Nat) (hn:0<n) : ¬dataLang n m [] := by
  rintro ⟨a,ha,ls,h⟩
  have e:=congrArg List.length h
  simp at e
  omega

theorem scan_exact (w : Word) (h : Bool) (n m : Nat) (hv:h=false→0<n) :
    scan w h n m=true ↔ if h then headLang n m w else dataLang n m w := by
  induction w generalizing h n m with
  | nil=>
    cases h with
    | true=>simp [scan,header_nil]
    | false=>simp [scan,data_nil _ _ (hv rfl)]
  | cons b w ih=>
    have hn:=next_bounds h b n m hv
    cases h with
    | true=>
      cases b with
      | true=>
        simpa [scan,next,true_header] using ih true (n+1) m (by simp)
      | false=>
        by_cases hz:n=0
        · subst n
          simpa [scan,next,false_header,zero_data] using ih true 0 (m+1) (by decide)
        · have hpos:0<n:=by omega
          simpa [scan,next,hz,false_header] using ih false n m (by intro;exact hpos)
    | false=>
      have hpos:=hv rfl
      by_cases he:n=1
      · subst n
        simpa [scan,next,data_cons 1 m w b (by decide),zero_data] using ih true 0 (m+1) (by decide)
      · have hpos':0<n-1:=by omega
        simpa [scan,next,he,data_cons n m w b hpos] using ih false (n-1) m (by intro;exact hpos')

theorem scan_decode (w : Word) : scan w true 0 0=(decode w).isSome := by
  apply Bool.eq_iff_iff.mpr
  rw [scan_exact w true 0 0 (by decide)]
  simp only [if_true,headLang,List.replicate_zero,List.nil_append,List.append_nil]
  constructor
  · rintro ⟨ls,rfl⟩
    simp [decode_complete]
  · intro h
    cases he:decode w with
    | none=>simp [he] at h
    | some ls=>exact ⟨ls,(decode_sound w ls he).symm⟩

/-- Actual unrestricted dynamic nested-list grammar, not a fixed-arity
specialization. The literal machine consumes only the supplied record,
maintains two physical unary counters, and compares the actual suffix. -/
theorem listOK_rep : BRep (fun w=>(decode w).isSome) := by
  have h:=scan_rep
  have e:(fun w=>scan w true 0 0)=(fun w=>(decode w).isSome):=funext scan_decode
  rw [e] at h
  exact h

#print axioms scan_exact
#print axioms scan_decode
#print axioms listOK_rep
end ATG.PaperII.PCMListSemantics
