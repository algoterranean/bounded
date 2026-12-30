import Specialize
namespace ATG.PaperII.CensusSpecialize2702
open PCMClocked PCMEnum RawGuard2694 ConePack BatchModel
open PaperI.Native (mark)

def failedMenu (h:Routine)(F:Raw):List Raw→List Raw→Bool
  | [],[]=>true
  | x::xs,w::ws=>
    ((do let c←decodeCert w;let a←searchCert h x c;pure (!val F a)).getD false) &&
    failedMenu h F xs ws
  | _,_=>false

theorem failedMenu_sound (h:Routine)(F:Raw)(xs ws:List Raw)
    (H:failedMenu h F xs ws=true):
    ∀ x∈xs,val F (searchValue h x)=false := by
  induction xs generalizing ws with
  | nil=>simp
  | cons x xs ih=>
    cases ws with
    | nil=>simp [failedMenu] at H
    | cons w ws=>
      simp only [failedMenu,Bool.and_eq_true] at H
      intro a ha
      rcases List.mem_cons.mp ha with he|hm
      · subst a
        have hc:=H.1
        cases hd:decodeCert w with
        | none=>simp [hd,Bind.bind,Option.bind] at hc
        | some c=>
          cases hv:searchCert h x c with
          | none=>simp [hd,hv,Bind.bind,Option.bind] at hc
          | some b=>
            rw [searchCert_sound hv]
            simpa [hd,hv,Bind.bind,Option.bind] using hc
      · exact ih ws H.2 a hm

def failedPrefix (atRecipe:Nat→Routine)(i:Nat)(F:Raw)(inputs:Nat→List Raw)(wire:Raw):Bool :=
  match decode wire with
  | none=>false
  | some stages=> (stages.length==i+1) && (List.range stages.length).all (fun j=>
      match decode (stages[j]?.getD []) with
      | none=>false
      | some ws=>failedMenu (atRecipe j) F (inputs j) ws)

theorem failedPrefix_sound (atRecipe:Nat→Routine)(i:Nat)(F:Raw)(inputs:Nat→List Raw)(wire:Raw)
    (H:failedPrefix atRecipe i F inputs wire=true)(j:Nat)(hj:j≤i):
    ∀ x∈inputs j,val F (searchValue (atRecipe j) x)=false := by
  unfold failedPrefix at H
  cases hd:decode wire with
  | none=>simp [hd] at H
  | some stages=>
    simp only [hd,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at H
    have hr:=H.2 j (List.mem_range.mpr (by omega))
    cases he:decode (stages[j]?.getD []) with
    | none=>simp [he] at hr
    | some ws=>simp only [he] at hr; exact failedMenu_sound _ _ _ _ hr

/-- Fixed descriptor source histories are replayed against their actual
inputs; the receipt cannot select an arbitrary producer or subroster.
The outer paid scale/index cap is independently checked by the caller. -/
def sourcePayload (R:Checker)(m N:Nat)(C:List Raw)(g h:Routine)(F:Raw)(gc hc:Raw):
    Option (Pack×Pack) := do
  let gcert←decodeCert gc
  let hcert←decodeCert hc
  let rows←searchCert g (mark (List.replicate m true)) gcert
  let L←decode rows
  let wire←searchCert h (mark (List.replicate N true)) hcert
  let (p,s)←subPack R N C L wire
  if !(negativeRaws s).isEmpty && residual (negativeRaws s)==F then some (p,s) else none

theorem sourcePayload_sound (R:Checker)(m N:Nat)(C:List Raw)(g h:Routine)(F gc hc:Raw)
    (p s:Pack)(H:sourcePayload R m N C g h F gc hc=some (p,s)):
    ∃ L, decode (searchValue g (mark (List.replicate m true)))=some L ∧
      subPack R N C L (searchValue h (mark (List.replicate N true)))=some (p,s) ∧
      F=residual (negativeRaws s) := by
  unfold sourcePayload at H
  cases hd:decodeCert gc with
  | none=>simp [hd,Bind.bind,Option.bind] at H
  | some gcert=>
    cases he:decodeCert hc with
    | none=>simp [hd,he,Bind.bind,Option.bind] at H
    | some hcert=>
      cases hg:searchCert g (mark (List.replicate m true)) gcert with
      | none=>simp [hd,he,hg,Bind.bind,Option.bind] at H
      | some rows=>
        cases hl:decode rows with
        | none=>simp [hd,he,hg,hl,Bind.bind,Option.bind] at H
        | some L=>
          cases hh:searchCert h (mark (List.replicate N true)) hcert with
          | none=>simp [hd,he,hg,hl,hh,Bind.bind,Option.bind] at H
          | some wire=>
            cases hp:subPack R N C L wire with
            | none=>simp [hd,he,hg,hl,hh,hp,Bind.bind,Option.bind] at H
            | some pair=>
              obtain ⟨p0,s0⟩:=pair
              simp [hd,he,hg,hl,hh,hp,Bind.bind,Option.bind] at H
              obtain ⟨hb,pe,se⟩:=H
              subst p;subst s
              rw [searchCert_sound hg,searchCert_sound hh]
              exact ⟨L,hl,hp,hb.2.symm⟩

def guardedSource (R:Checker)(m N i:Nat)(C:List Raw)(g h:Routine)(F:Raw)
    (atRecipe:Nat→Routine)(inputs:Nat→List Raw)(wire:Raw):Bool :=
  match decode wire with
  | some [gc,hc,guardWire]=> (sourcePayload R m N C g h F gc hc).isSome &&
                          failedPrefix atRecipe i F inputs guardWire
  | _=>false

theorem guardedSource_exact (R:Checker)(m N i:Nat)(C:List Raw)(g h:Routine)(F:Raw)
    (atRecipe:Nat→Routine)(inputs:Nat→List Raw)(gc hc guardWire:Raw)
    (H:guardedSource R m N i C g h F atRecipe inputs (encode [gc,hc,guardWire])=true):
    (∀ j≤i,∀ x∈inputs j,val F (searchValue (atRecipe j) x)=false) ∧
    ∃ L p s, subPack R N C L (searchValue h (mark (List.replicate N true)))=some (p,s) ∧
      F=residual (negativeRaws s) ∧
      ValidPack R N C p := by
  simp only [guardedSource,decode_complete,Bool.and_eq_true] at H
  refine ⟨fun j hj=>failedPrefix_sound _ _ _ _ _ H.2 j hj,?_⟩
  cases hp:sourcePayload R m N C g h F gc hc with
  | none=>simp [hp] at H
  | some pair=>
    obtain ⟨p,s⟩:=pair
    obtain ⟨L,_,hs,hf⟩:=sourcePayload_sound _ _ _ _ _ _ _ _ _ _ _ hp
    exact ⟨L,p,s,hs,hf,(subPack_transport _ _ _ _ _ _ _ hs).1⟩

#print axioms failedMenu_sound
#print axioms failedPrefix_sound
#print axioms sourcePayload_sound
#print axioms guardedSource_exact
end ATG.PaperII.CensusSpecialize2702
