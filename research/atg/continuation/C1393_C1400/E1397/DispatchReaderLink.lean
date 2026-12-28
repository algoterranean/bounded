import ReaderLive
/-! One fixed 8-live-state native dispatcher and both oriented readers.
No meta-level orientation selection or register reinitialization. -/
namespace ATG.PaperII.DispatchReaderLink1397
open PaperI.Native ATG.PaperII.Loader
open ATG.PaperII.Comparator (branchCode branchCfg)
open ATG.PaperII.WidthBodyLink1341 (branch_legal branch_chain suffix_iteration)
open ATG.PaperII.StatusStrip1308 (iterate_add tab)
open ATG.PaperII.PositiveNativeRecord1276.Standalone (iterate iterate_chain)
open ATG.PaperII.WidthRegister1341 (widthHeader)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000

theorem prefix_iter (A B:Code) (F:Bits) (c:Config) (yes no T i t:Nat)
    (ha:Legal .search A) (hi:Inv .search (some A) F T i c)
    (hz:c.state<A.q) (hl:∀ j<t,(iterate (step .search (some A) F) c j).state<A.q):
    iterate (step .search (some (branchCode A B yes no)) F) c t=
      branchCfg A.q (A.q+yes) (A.q+no) (iterate (step .search (some A) F) c t):=by
  have hc:=branch_chain A B F c yes no T i t ha hi (fun j hj=>by rw [makeChain_getD_at _ _ _ _ _ (by omega),←iterate_chain];exact hl j hj) hz
  have hlen:t<(makeChain (step .search (some A) F) c t).length:=by simp [makeChain_length]
  rw [iterate_chain,iterate_chain,hc,List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_eq_getElem hlen]
  simp [List.getD_eq_getElem?_getD,List.getElem?_eq_getElem hlen]

def readers:Code:=branchCode (SuffixReader1389.code true) (SuffixReader1389.code false) 3 4

def code:Code:=branchCode OrientationDispatch1397.code readers 0 3

theorem readers_legal:Legal .search readers:=branch_legal _ _ _ _ (SuffixReader1389.legal _) (SuffixReader1389.legal _) (by decide) (by decide)

theorem legal:Legal .search code:=branch_legal _ _ _ _ OrientationDispatch1397.legal readers_legal (by decide) (by decide)

theorem parse:parseMarked .search (markedCode .search code)=some code:=serialize_exact _ _ legal

theorem ready_dispatch (mir:Bool) (F:Bits) (T h i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some OrientationDispatch1397.code) F T i (OrientationDispatch1397.C mir T 0 h 0 o):=by
  cases mir <;> simp [PaperI.Native.Inv,OrientationDispatch1397.C,ATG.PaperII.UnaryHalve1349.cfg,ATG.PaperII.CountedCycle1381.out,OrientationDispatch1397.code,codeQ,tapes,tab,hh,ho] <;>
    exact ⟨fun a ha=>ATG.PaperII.RowPadNative1333.count_lt _ _,fun a ha=>ATG.PaperII.RowPadNative1333.count_lt _ _⟩

theorem ready_reader (mir:Bool) (F:Bits) (T h i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some (SuffixReader1389.code (!mir))) F T i (SuffixReader1389.C (!mir) T 0 h 0 0 o):=by
  rw [←OrientationDispatch1397.reader_ready]
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ready_dispatch mir F T h i o hh ho
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  exact Nat.zero_le _

theorem ready_readers (mir:Bool) (F:Bits) (T h i:Nat) (o:Bits) (hh:h≤F.length+1) (ho:o.length≤i):
    Inv .search (some readers) F T i
      (shiftConfig (if mir then 3 else 0) (SuffixReader1389.C (!mir) T 0 h 0 0 o)):=by
  obtain ⟨_,h1,h2,h3,h4,h5,h6⟩:=ready_reader mir F T h i o hh ho
  refine ⟨?_,h1,h2,h3,h4,h5,h6⟩
  cases mir
  · change 0≤7;decide
  · change 3≤7;decide

theorem dispatch (mir:Bool) (F:Bits) (T h i:Nat) (o:Bits) (hT:1≤T) (hh:h≤F.length+1) (ho:o.length≤i):
    iterate (step .search (some code) F) (OrientationDispatch1397.C mir T 0 h 0 o) 2=
      shiftConfig 2 (shiftConfig (if mir then 3 else 0) (SuffixReader1389.C (!mir) T 0 h 0 0 o)):=by
  unfold code
  rw [prefix_iter _ _ _ _ _ _ T i _ OrientationDispatch1397.legal (ready_dispatch mir F T h i o hh ho) (by change 0<2;decide)
    (fun j hj=>OrientationDispatch1397.live mir F T h j o hh hj),OrientationDispatch1397.run mir F T h o hT hh]
  cases mir <;> rfl

theorem readers_run (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hT:width q≤T) (ho:o.length≤i):
    iterate (step .search (some readers) (widthHeader q++D))
      (shiftConfig (if mir then 3 else 0) (SuffixReader1389.C (!mir) T 0 (q+2-width q) 0 0 o)) (2*(width q-1)+3)=
      shiftConfig 3 (SuffixReader1389.C (!mir) T 3 (q+2) 0 (width q) o):=by
  let F:=widthHeader q++D
  have hh:q+2-width q≤F.length+1:=by
    have h:q+2≤F.length+1:=by simp [F,widthHeader]
    omega
  cases mir
  · change iterate (step .search (some (branchCode (SuffixReader1389.code true) (SuffixReader1389.code false) 3 4)) F)
      (SuffixReader1389.C true T 0 (q+2-width q) 0 0 o) (2*(width q-1)+3)=_
    have hr:Inv .search (some (SuffixReader1389.code true)) F T i (SuffixReader1389.C true T 0 (q+2-width q) 0 0 o):=ready_reader false F T _ i o hh ho
    rw [prefix_iter _ _ _ _ _ _ T i _ (SuffixReader1389.legal _) hr (by change 0<3;decide)
      (fun j hj=>ReaderLive1397.raw_live true D q T j o hT hj),SuffixReader1389.raw_run true D q T o hT]
    rfl
  · change iterate (step .search (some (branchCode (SuffixReader1389.code true) (SuffixReader1389.code false) 3 4)) F)
      (shiftConfig (SuffixReader1389.code true).q (SuffixReader1389.C false T 0 (q+2-width q) 0 0 o)) (2*(width q-1)+3)=_
    have hr:Inv .search (some (SuffixReader1389.code false)) F T i (SuffixReader1389.C false T 0 (q+2-width q) 0 0 o):=ready_reader true F T _ i o hh ho
    rw [suffix_iteration _ _ _ _ _ _ _ _ _ (SuffixReader1389.legal _) (SuffixReader1389.legal _) hr,SuffixReader1389.raw_run false D q T o hT]
    rfl

theorem run (mir:Bool) (D:Bits) (q T i:Nat) (o:Bits) (hT:width q≤T) (ho:o.length≤i):
    iterate (step .search (some code) (widthHeader q++D)) (OrientationDispatch1397.C mir T 0 (q+2-width q) 0 o)
      (2+(2*(width q-1)+3))=shiftConfig 5 (SuffixReader1389.C (!mir) T 3 (q+2) 0 (width q) o):=by
  let F:=widthHeader q++D
  have hh:q+2-width q≤F.length+1:=by
    have h:q+2≤F.length+1:=by simp [F,widthHeader]
    omega
  rw [iterate_add,dispatch mir F T _ i o (by have h:=SuffixReader1389.width_pos q;omega) hh ho]
  change iterate (step .search (some (branchCode OrientationDispatch1397.code readers 0 3)) F)
    (shiftConfig OrientationDispatch1397.code.q (shiftConfig (if mir then 3 else 0) (SuffixReader1389.C (!mir) T 0 (q+2-width q) 0 0 o))) (2*(width q-1)+3)=_
  rw [suffix_iteration _ _ _ _ _ _ _ _ _ OrientationDispatch1397.legal readers_legal (ready_readers mir F T _ i o hh ho),readers_run mir D q T i o hT ho]
  cases mir <;> rfl

#print axioms run
#print axioms dispatch
#print axioms readers_run
end ATG.PaperII.DispatchReaderLink1397
