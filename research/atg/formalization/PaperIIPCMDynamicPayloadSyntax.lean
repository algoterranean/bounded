import PaperIIPCMDynamicPayloadFields
import PaperIIPCMPermitTableFull
import PaperIIPCMListCountFull
import PaperIIPCMCertSyntaxExact

/-! Native arbitrary literal payload syntax. No unchecked projection
default may stand for a successful certificate decode. Each nested
certificate list is decoded and every actual member checked; the
inclusive table loop has one true sentinel at the list end. -/
namespace ATG.PaperII.PCMDynamicPayloadSyntax
open PaperI.Native PCMKernelClosure PCMRecordFields PCMRecordCompose PCMRecordLengthOrder
open PCMRecordLocal PCMEventFrontCore PCMEventFrontExact
open PCMCheckerWord PCMChecker PCMNativeCert ConePack PCMPermitTableAlgebra
open PCMDynamicPayloadFields
set_option maxHeartbeats 500000

def listLength:Word→Word:=PCMListCountFull.listLength
def certAt (w:Word):Word:=PCMIndexFull.lookup w
def listEnd (w:Word):Bool:=lenLE (fun w=>listLength (right w)) left w
theorem listEnd_rep:BRep listEnd:=
  lenLE_rep _ _ (PCMWordCompFull.wordComp listLength right PCMListCountFull.count_rep PCMRight.right_rep) PCMLeft.left_rep

def certLocal (w:Word):Bool:=listEnd w || certSyntax (certAt w)
theorem certLocal_rep:BRep certLocal:=
  PCMBooleanClosure.disjunction _ _ listEnd_rep (PCMBooleanComp.boolComp certSyntax certAt certSyntax_rep PCMIndexFull.lookup_rep)

def certListSyntax (w:Word):Bool:=(decode w).isSome && allOf certLocal listLength id w
theorem certListSyntax_rep:BRep certListSyntax:=
  PCMConjunctionFull.conjunction _ _ PCMListSemantics.listOK_rep
    (allOf_rep PCMPermitTableFull.table _ _ _ certLocal_rep PCMListCountFull.count_rep PCMIdentity.identity_rep)

theorem certList_present (ls:List Word):
    (decodeCertList ls).isSome=true ↔ ∀ w∈ls,(decodeCert w).isSome=true :=by
  induction ls with
  | nil=>simp [decodeCertList]
  | cons w ls ih=>
    have he:(decodeCertList (w::ls)).isSome=((decodeCert w).isSome && (decodeCertList ls).isSome):=by
      cases h:decodeCert w <;> cases hh:decodeCertList ls <;>
        simp [decodeCertList,h,hh,Bind.bind,Option.bind]
    rw [he,Bool.and_eq_true,ih]
    simp

theorem certListSyntax_exact (w:Word):
    certListSyntax w=true ↔ ∃ ls,decode w=some ls ∧ (decodeCertList ls).isSome=true :=by
  unfold certListSyntax
  cases he:decode w with
  | none=>simp
  | some ls=>
    have hW:encode ls=w:=decode_sound _ _ he
    have hl:(listLength w).length=ls.length:=by simp [listLength,PCMListCountFull.listLength,he]
    simp only [Option.isSome_some,Bool.true_and,allOf_exact,hl,id_eq,Option.some.injEq,exists_eq_left]
    have hex:(∃ ls',ls=ls' ∧ (decodeCertList ls').isSome=true) ↔ (decodeCertList ls).isSome=true:=by
      constructor
      · rintro ⟨ls',rfl,h⟩;exact h
      · intro h;exact ⟨ls,rfl,h⟩
    rw [hex,certList_present]
    constructor
    · intro h u hu
      obtain ⟨j,hj,rfl⟩:=List.getElem_of_mem hu
      have hh:=h j (by omega)
      have hend:listEnd (pairRaw (List.replicate j true) w)=false:=by
        apply Bool.eq_false_iff.mpr
        intro hz
        have hle:ls.length≤j:=by simpa [listEnd,lenLE_exact,left_pair,right_pair,hl] using hz
        omega
      rw [certLocal,hend,Bool.false_or,certAt,←hW,PCMIndexFull.lookup_encoded,List.length_replicate,List.getElem?_eq_getElem hj,Option.getD_some] at hh
      exact (certSyntax_exact _).mp hh
    · intro h j hj
      by_cases hlt:j<ls.length
      · have hc:=h ls[j] (List.getElem_mem hlt)
        have hc':certSyntax (certAt (pairRaw (List.replicate j true) w))=true:=by
          rw [certAt,←hW,PCMIndexFull.lookup_encoded,List.length_replicate,List.getElem?_eq_getElem hlt,Option.getD_some]
          exact (certSyntax_exact _).mpr hc
        simp [certLocal,hc']
      · have hend:listEnd (pairRaw (List.replicate j true) w)=true:=by
          simp [listEnd,lenLE_exact,left_pair,right_pair,hl,show ls.length≤j by omega]
        simp [certLocal,hend]

def payloadSyntax (w:Word):Bool:=
  arity 5 (payload w) && certListSyntax (memberWords w) &&
    certSyntax (acceptance w) && certListSyntax (failureWords w)
theorem payloadSyntax_rep:BRep payloadSyntax:=by
  have h0:BRep (fun w=>arity 5 (payload w)):=PCMBooleanComp.boolComp _ _ (arity_rep 5) (arg_rep 2)
  have h1:BRep (fun w=>certListSyntax (memberWords w)):=PCMBooleanComp.boolComp certListSyntax memberWords certListSyntax_rep (pfield_rep 1)
  have h2:BRep (fun w=>certSyntax (acceptance w)):=PCMBooleanComp.boolComp certSyntax acceptance certSyntax_rep (pfield_rep 2)
  have h3:BRep (fun w=>certListSyntax (failureWords w)):=PCMBooleanComp.boolComp certListSyntax failureWords certListSyntax_rep (pfield_rep 3)
  exact PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ (PCMConjunctionFull.conjunction _ _ h0 h1) h2) h3

#print axioms listEnd_rep
#print axioms certLocal_rep
#print axioms certListSyntax_rep
#print axioms certList_present
#print axioms certListSyntax_exact
#print axioms payloadSyntax_rep
end ATG.PaperII.PCMDynamicPayloadSyntax
