import LiftTerm2469
import PackedList2458
namespace ATG.PaperII.RawGuard2461
open ATG.PaperII ATG.PaperII.BatchModel ATG.PaperII.PCMKernelClosure
open ATG.PaperII.PackedList2458 ATG.C2438 ATG.C2430 G2436 G2444
open ATG.BinaryPVFormation ATG.BinaryPVCut ATG.BinaryPVBaseAxioms ATG.BinaryPVSelect
open ATG.BinaryPVCompare ATG.BinaryPVProof ATG.NativeSharpCode2428
noncomputable section
local instance (p:Prop):Decidable p:=Classical.propDecidable p

def count3 (count:Term 1):Term 3 := .app (.compose count) (fun _=>.var 0)
def lookup3 (lookup:Term 2):Code 4 :=
 .compose (.app (.compose lookup) ![.var 0,.var 1])
def chosenLiftTerm (count:Term 1)(lookup:Term 2):Term 3 :=
 let c:=count3 count
 chooseT (eqT c one) (.var 2)
  (liftFamilyTerm (lookup3 lookup) c (wordClock (.var 0)) (.var 1) (.var 2))

theorem liftResidual_family (fs:List CNF)(j:Nat)(w:Word):
 liftResidual (fs.map encodeCNF) j (w++[true]) =
 match fs with
 | []=>w++[true]
 | [_]=>w++[true]
 | _=>Selector.familyInject fs j w++[true] := by
 cases fs with
 | nil=>rfl
 | cons f fs=>
   cases fs with
   | nil=>rfl
   | cons g fs=>
     have h:∀ f:CNF,parsed (encodeCNF f)=f:=by intro f;rw [parsed,RawParser.parse_complete];rfl
     simp [liftResidual,List.map_map,Function.comp_def,h,(RawParser.stripMarker_iff _ _).mpr rfl]

theorem chosenLift_exact (count:Term 1)(lookup:Term 2)
 (hcount:∀ w:Word,evalTerm count (fun _=>markNum w)=((ConePack.decode w).getD []).length)
 (hlookup:∀ (L:List Word)(i:Nat)(hi:i<L.length),evalTerm lookup ![i,markNum (ConePack.encode L)]=decodeBits L[i])
 (fs:List CNF)(sel:Nat)(w:Word)(hsel:sel<fs.length):
 (evalTerm (chosenLiftTerm count lookup) ![markNum (ConePack.encode (fs.map encodeCNF)),sel,markNum w]).bits =
    liftResidual (fs.map encodeCNF) sel (w++[true]) := by
 let x:Args 3:=![markNum (ConePack.encode (fs.map encodeCNF)),sel,markNum w]
 let c:=count3 count
 have hc:evalTerm c x=fs.length:=by
   change evalTerm count (fun _=>markNum (ConePack.encode (fs.map encodeCNF)))=_
   rw [hcount,ConePack.decode_complete];simp
 have hF:(evalTerm (wordClock (.var 0)) x).size=(ConePack.encode (fs.map encodeCNF)).length:=
   wordClock_exact _ _ _ rfl
 have hL:∀ i (hi:i<fs.length),evalCode (lookup3 lookup) (push i x)=markNum (rawBody fs[i]):=by
   intro i hi
   have he:(fun k=>evalTerm ((![.var 0,.var 1]:Fin 2→Term 4) k) (push i x))=
     ![i,markNum (ConePack.encode (fs.map encodeCNF))]:=by
     funext k
     cases k using Fin.cases with
     | zero=>rfl
     | succ k=>have hk:k=0:=Fin.eq_zero k;subst k;rfl
   change evalTerm lookup _=_
   rw [he,hlookup (fs.map encodeCNF) i (by simpa),List.getElem_map]
   change decodeBits (rawBody fs[i]++[true])=markNum (rawBody fs[i])
   rw [←decode_bits (markNum (rawBody fs[i])),marked_bits]
 have hf:=liftFamilyTerm_exact (lookup3 lookup) c (wordClock (.var 0)) (.var 1) (.var 2)
   x fs sel w hc (by rw [hF];exact budget_frame fs) rfl rfl hL
 change (evalTerm (chooseT (eqT c one) (.var 2) (liftFamilyTerm (lookup3 lookup) c (wordClock (.var 0)) (.var 1) (.var 2))) x).bits=_
 rw [chooseTerm_exact,eqT_value,hc]
 change (if (if fs.length=1 then 1 else 0)=0 then evalTerm (liftFamilyTerm (lookup3 lookup) c (wordClock (.var 0)) (.var 1) (.var 2)) x else markNum w).bits=_
 rw [hf,liftResidual_family]
 cases fs with
 | nil=>simp at hsel
 | cons f fs=>
   cases fs with
   | nil=>simp [marked_bits]
   | cons g fs=>simp [marked_bits]

/-- Native WRep on historical ConePack [raw roster, unary selected index,
marked original certificate]. Both trailing-zero bits and singleton case
are retained exactly. -/
theorem native_lift_residual_legal :
 ∃ f:Word→Word,WRep f ∧ ∀ (L:List Word)(j:Nat)(w:Word),
  (∀ F∈L,(RawParser.parse F).isSome=true) → j<L.length →
  f (ConePack.encode [ConePack.encode L,List.replicate j true,w++[true]]) =
    liftResidual L j (w++[true]) := by
 obtain ⟨count,hcount⟩:=actual_packed_length_formed
 obtain ⟨lookup,hlookup⟩:=actual_packed_lookup_decoded_formed
 obtain ⟨markedLookup,hmarkedLookup⟩:=actual_packed_lookup_formed
 let pick (i:Nat):Term 1:=.app (.compose markedLookup) ![numTerm i,.var 0]
 let pickRaw (i:Nat):Term 1:=.app (.compose lookup) ![numTerm i,.var 0]
 let σ:Sub 3 1:=![pick 0,len (wordClock (pick 1)),pickRaw 2]
 let term:=substTerm σ (chosenLiftTerm count lookup)
 obtain ⟨f,hf,he⟩:=actual_formed_unary_WRep term
 refine ⟨f,hf,fun L j w hL hj=>?_⟩
 let W:List Word:=[ConePack.encode L,List.replicate j true,w++[true]]
 have hp (i:Nat)(hi:i<W.length):
   evalTerm (pick i) (fun _=>markNum (ConePack.encode W))=markNum W[i] := by
   change evalTerm markedLookup _=_
   have hx:(fun k=>evalTerm ((![numTerm i,.var 0]:Fin 2→Term 1) k)
       (fun _=>markNum (ConePack.encode W)))=![i,markNum (ConePack.encode W)]:=by
       funext k;cases k using Fin.cases with
       | zero=>exact numTerm_exact _ _
       | succ k=>have h:k=0:=Fin.eq_zero k;subst k;rfl
   rw [hx,hmarkedLookup _ _ hi]
 have hd:evalTerm (pickRaw 2) (fun _=>markNum (ConePack.encode W))=markNum w := by
   change evalTerm lookup _=_
   have hx:(fun k=>evalTerm ((![numTerm 2,.var 0]:Fin 2→Term 1) k)
     (fun _=>markNum (ConePack.encode W)))=![2,markNum (ConePack.encode W)]:=by
     funext k;cases k using Fin.cases with
     | zero=>exact numTerm_exact _ _
     | succ k=>have h:k=0:=Fin.eq_zero k;subst k;rfl
   rw [hx,hlookup W 2 (by simp [W])]
   change decodeBits (w++[true])=markNum w
   rw [←decode_bits (markNum w),marked_bits]
 have hx:(fun k=>evalTerm (σ k) (fun _=>markNum (ConePack.encode W)))=
   ![markNum (ConePack.encode L),j,markNum w]:=by
   funext k
   cases k using Fin.cases with
   | zero=>exact hp 0 (by simp [W])
   | succ k=>cases k using Fin.cases with
     | zero=>
       change (evalTerm (wordClock (pick 1)) (fun _=>markNum (ConePack.encode W))).size=j
       rw [wordClock_exact _ _ _ (hp 1 (by simp [W]))]
       simp [W]
     | succ k=>have h:k=0:=Fin.eq_zero k;subst k;exact hd
 let fs:=L.map parsed
 have heq:fs.map encodeCNF=L := by
   unfold fs
   rw [List.map_map]
   calc
     _ = L.map id := List.map_congr_left (fun F hF=>by
       have hf:=hL F hF
       cases h:RawParser.parse F with
       | none=>simp [h] at hf
       | some g=>change encodeCNF (parsed F)=F
                 rw [parsed,h,Option.getD_some]
                 exact RawParser.parse_sound h)
     _ = _ := List.map_id _
 change f (ConePack.encode W)=_
 rw [he]
 change (evalTerm (substTerm σ (chosenLiftTerm count lookup)) (fun _=>markNum (ConePack.encode W))).bits=_
 rw [G2436.eval_subst,hx,←heq,chosenLift_exact count lookup hcount hlookup fs j w (by simpa [fs] using hj)]

#print axioms native_lift_residual_legal
end
end ATG.PaperII.RawGuard2461
