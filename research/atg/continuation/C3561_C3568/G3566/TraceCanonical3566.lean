import ReplyFormed3558
namespace G3510
open PaperI.Native PaperI.NativeFormula PaperI.RankFormula PaperI.TerminalFormula
open PaperI.LiveProof PaperI.TransitionProof PaperI.StandardClocked
open ATG.TwoSorted ATG.StandardV0 ATG.CanonicalStrings ATG.BinaryPVConcreteBridge
open G3494
set_option maxHeartbeats 3000000

-- A genuine packed historical record has no free rank/row padding
-- once its horizon, code and input are fixed.
theorem packed_canonical_same {C:Code}{E raw W W':Bits}{T:Nat}
    (hp:parseMarked .decision E=some C)
    (h:checkPackedTrace .decision E (mark raw) T W=true)
    (h':checkPackedTrace .decision E (mark raw) T W'=true):W=W':=by
  obtain ⟨R,Z,hg,hW,hw⟩:=(checkPacked_exact (unmark_mark raw)).mp h
  obtain ⟨R',Z',hg',hW',hw'⟩:=(checkPacked_exact (unmark_mark raw)).mp h'
  obtain ⟨hr,cs,hdec,hrows⟩:=(wireTrace_exact (unmark_mark raw)).mp hw
  obtain ⟨hr',cs',hdec',hrows'⟩:=(wireTrace_exact (unmark_mark raw)).mp hw'
  rw [traceMachine_valid hp] at hr hr' hdec hdec' hrows hrows' hW hW'
  change RankOK C.q (width C.q) R at hr
  change RankOK C.q (width C.q) R' at hr'
  have hR:R=R':=by
    apply List.ext_getElem
    · exact hr.1.trans hr'.1.symm
    · intro i hi hi'
      have hl:=hr.1
      obtain ⟨w,v⟩:=hr.2.1 i (by omega : i<C.q+2)
      obtain ⟨w',v'⟩:=hr'.2.1 i (by omega : i<C.q+2)
      have hh := beValue_injective (w.trans w'.symm) (v.trans v'.symm)
      simpa [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hi'] using hh
  have hcs:cs=cs':=checkRows_unique ((checkRows_exact _ _ _ _ _).mpr hrows)
    ((checkRows_exact _ _ _ _ _).mpr hrows')
  have hz:Z=cs.map (encodeWire .decision C.q raw.length T):=
    decodeList_canonical (fun _ _ h=>decodeWire_canonical h) hdec
  have hz':Z'=cs'.map (encodeWire .decision C.q raw.length T):=
    decodeList_canonical (fun _ _ h=>decodeWire_canonical h) hdec'
  rw [hW,hW',hR,hz,hz',hcs]

theorem firstRecord_word_functional {q b n t q' b' n' t':Nat}
    {E F W W':Bits}{v v':Bool}
    (h:Eval listModel (dynamicEnv q b n t) (traceStrings E W F) (firstRecord v))
    (h':Eval listModel (dynamicEnv q' b' n' t') (traceStrings E W' F) (firstRecord v')):
    t=t'∧v=v'∧W=W':=by
  obtain ⟨ht,hv⟩:=standard_firstRecord_functional h h'
  obtain ⟨C,raw,R,Z,cs,hp,hq,hb,hf,hn,hg,hpack,hdec,hrows,hv0⟩:=firstRecord_sound h
  obtain ⟨C',raw',R',Z',cs',hp',hq',hb',hf',hn',hg',hpack',hdec',hrows',hv0'⟩:=firstRecord_sound h'
  have he:C'=C:=Option.some.inj (hp'.symm.trans hp)
  subst C'
  have he':raw'=raw:=by simpa [unmark_mark] using congrArg unmark (hf'.symm.trans hf)
  subst raw'
  subst F;subst q;subst b;subst n;subst q';subst b';subst n';subst t
  exact ⟨rfl,hv,packed_canonical_same hp
    ((valid_native_formula_exact hp).mp h.1) ((valid_native_formula_exact hp).mp h'.1)⟩

#print axioms packed_canonical_same
#print axioms firstRecord_word_functional
end G3510
