import PhysicalNames

/-! A bounded search-mode native program can be interpreted by the
already verified variable-code decision runtime. The two search work
tapes and input action are carried unchanged; the third decision tape
stores the append-only output (symbols 1 and 2). No unbounded universal
interpreter is assumed in these finite row/table identities. -/
namespace ATG.PaperII.SearchShadow2463
open PaperI.Native Loader
noncomputable section
set_option maxHeartbeats 1400000

def a (r:Row)(j:Nat):Nat:=r.actions.getD j 0

def shadowRow (r:Row):Row:=
  ⟨r.dest,[a r 0,a r 1,a r 5,0,0,a r 2,a r 3,a r 4,
    if a r 5=0 then 1 else 2,1,1]⟩

def shadowCode (C:Code):Code:=
  ⟨C.q,(List.range (C.q*972)).map (fun j=>shadowRow (C.rows.getD (j/27) (defaultRow C.q)))⟩

theorem action_bound (q:Nat)(r:Row)(h:rowOK .search q r=true)(j:Nat):a r j<3:=by
  obtain ⟨_,_,ha⟩:=(rowOK_iff .search q r).mp h
  by_cases hj:j<r.actions.length
  · unfold a
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hj]
    simp only [Option.getD_some]
    exact ha _ (List.getElem_mem hj)
  · unfold a
    rw [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega)]
    decide

theorem shadowRow_legal (q:Nat)(r:Row)(h:rowOK .search q r=true):
    rowOK .decision q (shadowRow r)=true:=by
  obtain ⟨hd,_,_⟩:=(rowOK_iff .search q r).mp h
  apply (rowOK_iff .decision q _).mpr
  refine ⟨hd,by simp [shadowRow,fields],?_⟩
  intro x hx
  simp only [shadowRow,List.mem_cons,List.mem_nil_iff,or_false] at hx
  rcases hx with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals first | exact action_bound q r h _ | decide | split <;> decide

theorem shadowCode_legal (C:Code)(h:Legal .search C):Legal .decision (shadowCode C):=by
  refine ⟨h.1,by simp [shadowCode,decision_scans],?_⟩
  intro r hr
  obtain ⟨j,hj,rfl⟩:=List.mem_map.mp hr
  have hj':j<C.q*972:=List.mem_range.mp hj
  have hlen:C.rows.length=C.q*36:=by simpa [search_scans] using h.2.1
  have hbound:j/27<C.rows.length:=by
    rw [hlen]
    omega
  apply shadowRow_legal
  apply h.2.2
  rw [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hbound]
  exact List.getElem_mem hbound

/-- All later scan digits are ignored by the shadow row selection.
27 is exactly the three additional ternary work-scan coordinates. -/
theorem index_div (s input a b c d e:Nat)(hc:c<3)(hd:d<3)(he:e<3):
    rowIndex .decision s input [a,b,c,d,e]/27 =
      rowIndex .search s input [a,b] := by
  unfold rowIndex scanCode
  simp only [decision_scans,search_scans,List.foldl_cons,List.foldl_nil]
  omega

theorem shadowRuleAt (C:Code)(h:Legal .search C)(s input a b c d e:Nat)
    (hs:s<C.q)(hi:input<4)(ha:a<3)(hb:b<3)(hc:c<3)(hd:d<3)(he:e<3):
    (shadowCode C).rows.getD (rowIndex .decision s input [a,b,c,d,e]) (defaultRow C.q)=
      shadowRow (C.rows.getD (rowIndex .search s input [a,b]) (defaultRow C.q)):=by
  have hbound:rowIndex .decision s input [a,b,c,d,e]<C.q*972:=by
    rw [←decision_scans]
    apply rowIndex_bound _ _ _ _ _
    · exact hs
    · exact hi
    · rfl
    · simpa using And.intro ha (And.intro hb (And.intro hc (And.intro hd he)))
  unfold shadowCode
  rw [List.getD_eq_getElem?_getD,List.getElem?_map,
      List.getElem?_range hbound,Option.map_some,Option.getD_some,index_div _ _ _ _ _ _ _ hc hd he]

/-- Exact finite shadow transition fields, sufficient to read original
search state, input move and output action from the translated table. -/
theorem shadowRow_fields (r:Row):
    (shadowRow r).dest=r.dest ∧
    (shadowRow r).actions.getD 0 0=a r 0 ∧
    (shadowRow r).actions.getD 1 0=a r 1 ∧
    (shadowRow r).actions.getD 2 0=a r 5 ∧
    (shadowRow r).actions.getD 5 0=a r 2 ∧
    (shadowRow r).actions.getD 6 0=a r 3 ∧
    (shadowRow r).actions.getD 7 0=a r 4 ∧
    (shadowRow r).actions.getD 8 0=(if a r 5=0 then 1 else 2):=by
  simp [shadowRow]

#print axioms shadowCode_legal
#print axioms index_div
#print axioms shadowRuleAt
#print axioms shadowRow_fields
end
end ATG.PaperII.SearchShadow2463
