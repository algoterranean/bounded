import HullBridge2998
import PaperITerminalFormula
namespace A3006
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.TypedNativeTotal ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.SourceMarkerClosure ATG.GrammarVPVSorted
open PaperI.Native
open PaperI.TerminalFormula
open A2998
abbrev Bits:=PaperI.Native.Bits
noncomputable section
set_option maxHeartbeats 1000000

/-- Exact same historical solver/degree, but query includes represented
submitted challenge. Reply has genuine first terminal and either a
represented YES witness or NO invalidity of that particular challenge. -/
def SignedTotal (U:Large Bits)(g:Nat→Routine):Prop:=
  ∃ E:Bits→Car .str,∃ d:Bits→Nat,
    TypedRep U g .str E ∧ TypedRep U g .num d ∧
    U.mem (fun x=>valid (E x)) ∧ U.mem (fun x=>0<d x) ∧
    ∀ F c:Bits→Car .str,TypedRep U g .str F→U.mem (fun x=>marked (F x))→TypedRep U g .str c→
      ∃ t:Bits→Nat,∃ Z W a:Bits→Car .str,∃ b:Bool,
        TypedRep U g .num t ∧ TypedRep U g .str Z ∧ TypedRep U g .str W ∧ TypedRep U g .str a ∧
        U.mem (fun x=>typedVerdict (E x) (d x) (F x) (t x) (Z x) (W x) b) ∧
        U.mem (fun x=>if b then markedVerify (F x) (a x) else ¬markedVerify (F x) (c x))

theorem typed_sign_unique (E F:Car .str)(d t t':Nat)(Z W Z' W':Car .str)(b b':Bool)
    (h:typedVerdict E d F t Z W b)(h':typedVerdict E d F t' Z' W' b'):
    b=b':=by
  obtain ⟨_,A,ha,⟨W0,hT⟩,_,_,hstate⟩:=h
  obtain ⟨_,A',ha',⟨W1,hT'⟩,_,_,hstate'⟩:=h'
  rw [ha] at ha'
  cases ha'
  have hs:=(genuine_first_unique ha hT.2.1 hT'.2.1).2
  rw [hstate,hstate'] at hs
  cases b <;> cases b' <;> simp_all

theorem large_not {U:Large Bits}{p:Bits→Prop}(h:¬U.mem p):U.mem (fun x=>¬p x):=by
  classical
  rcases U.split (U.mono (fun x _=>Classical.em (p x)) U.whole) with hp|hn
  · exact False.elim (h hp)
  · exact hn

theorem typed_to_signed (U:Large Bits)(g:Nat→Routine)(h:TypedTotal U g):SignedTotal U g:=by
  obtain ⟨E,d,hE,hd,hV,hpos,h⟩:=h
  refine ⟨E,d,hE,hd,hV,hpos,?_⟩
  intro F c hF hm hc
  obtain ⟨t,Z,W,b,ht,hZ,hW,hv,hb⟩:=h F hF hm
  cases b
  · have hn:¬U.mem (fun x=>markedVerify (F x) (c x)):=by
      intro hsat
      exact Bool.false_ne_true (hb.mpr ⟨c,hc,hsat⟩)
    exact ⟨t,Z,W,c,false,ht,hZ,hW,hc,hv,large_not hn⟩
  · obtain ⟨a,ha,hA⟩:=hb.mp rfl
    exact ⟨t,Z,W,a,true,ht,hZ,hW,ha,hv,hA⟩

theorem signed_to_typed (U:Large Bits)(g:Nat→Routine)(h:SignedTotal U g):TypedTotal U g:=by
  obtain ⟨E,d,hE,hd,hV,hpos,h⟩:=h
  refine ⟨E,d,hE,hd,hV,hpos,?_⟩
  intro F hF hm
  obtain ⟨t,Z,W,a,b,ht,hZ,hW,ha,hv,hpol⟩:=h F F hF hm hF
  refine ⟨t,Z,W,b,ht,hZ,hW,hv,?_⟩
  cases b
  · refine iff_of_false Bool.false_ne_true ?_
    rintro ⟨c,hc,hcval⟩
    obtain ⟨t',Z',W',a',b',ht',hZ',hW',ha',hv',hp'⟩:=h F c hF hm hc
    have hsame:U.mem (fun _=>false=b'):=U.mono (fun x hx=>typed_sign_unique _ _ _ _ _ _ _ _ _ _ _ hx.1 hx.2) (U.inter hv hv')
    cases b'
    · exact U.not_both hcval hp'
    · apply U.proper
      exact U.mono (fun _ hx=>Bool.false_ne_true hx) hsame
  · exact iff_of_true rfl ⟨a,ha,hpol⟩

theorem signed_typed_iff (U:Large Bits)(g:Nat→Routine):SignedTotal U g↔TypedTotal U g:=
  ⟨signed_to_typed _ _,typed_to_signed _ _⟩

#print axioms typed_sign_unique
#print axioms typed_to_signed
#print axioms signed_to_typed
#print axioms signed_typed_iff
end
end A3006
