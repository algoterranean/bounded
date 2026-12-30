import Signed3006
import NativeOuter2998
import PaperIISourceFiniteEnv
import PaperIIPCMRecordFields
import PaperIISourceUnaryClosure
namespace A3006
open ATG.PaperII ATG.PaperII.SourceModel ATG.PaperII.SaturatedSourceHull
open ATG.PaperII.LiteralVPVSourceHull ATG.PaperII.MarkedTypedBridge
open ATG.PaperII.SourceMarkerClosure ATG.GrammarVPVSorted
open ATG.PaperII.SourceNativeClosure ATG.PaperII.SourceFiniteEnv
open ATG.PaperII.PCMRecordFields ATG.PaperII.ConePack
open PaperI.Native A2966 A2990 A2998
noncomputable section
set_option maxHeartbeats 1000000

theorem unary_exact (w:Word)(h:w.all id=true):w=unaryBits w.length:=by
  induction w with
  | nil=>rfl
  | cons b w ih=>
    simp only [List.all_cons,Bool.and_eq_true,id_eq] at h
    obtain ⟨rfl,hw⟩:=h
    have he:=ih hw
    simp only [unaryBits,List.length_cons,List.replicate_succ]
    change true::w=true::List.replicate w.length true
    exact congrArg (List.cons true) he

theorem reply_parse_sound (z:Word)(r:NativeReply)(h:parseReply z=some r):replyWord r=z:=by
  unfold parseReply at h
  split at h
  · rename_i t d b w k a he
    split at h
    · rename_i hu
      cases h
      have hr:=decode_sound _ _ he
      simp only [Bool.and_eq_true] at hu
      unfold replyWord
      rw [←unary_exact t hu.1,←unary_exact d hu.2]
      exact hr
    · contradiction
  · contradiction

theorem nth_reply (r:NativeReply):
    nth 0 (replyWord r)=unaryBits r.elapsed ∧
    nth 1 (replyWord r)=unaryBits r.degree ∧
    nth 2 (replyWord r)=[r.yes] ∧
    nth 3 (replyWord r)=r.trace ∧
    nth 4 (replyWord r)=r.clock ∧
    nth 5 (replyWord r)=r.assignment:=by
  let ls:List Word:=[unaryBits r.elapsed,unaryBits r.degree,[r.yes],r.trace,r.clock,r.assignment]
  change nth 0 (encode ls)=_ ∧ nth 1 (encode ls)=_ ∧ nth 2 (encode ls)=_ ∧
    nth 3 (encode ls)=_ ∧ nth 4 (encode ls)=_ ∧ nth 5 (encode ls)=_
  rw [nth_encode ls 0 (by simp [ls]),nth_encode ls 1 (by simp [ls]),nth_encode ls 2 (by simp [ls]),
      nth_encode ls 3 (by simp [ls]),nth_encode ls 4 (by simp [ls]),nth_encode ls 5 (by simp [ls])]
  simp [ls]

theorem reply_rep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (t d:Bits→Nat)(Z W a:Bits→Car .str)(b:Bool)
    (ht:TypedRep U g .num t)(hd:TypedRep U g .num d)
    (hZ:TypedRep U g .str Z)(hW:TypedRep U g .str W)(ha:TypedRep U g .str a):
    Represented U g (fun x=>replyWord ⟨t x,d x,b,(Z x).val,(W x).val,(a x).val⟩):=by
  let f:List (Word→Word):=[fun x=>unaryBits (t x),fun x=>unaryBits (d x),fun _=>[b],
    fun x=>(Z x).val,fun x=>(W x).val,fun x=>(a x).val]
  have hf:∀ a'∈f,Represented U g a':=by
    intro a' hh
    simp [f] at hh
    rcases hh with rfl|rfl|rfl|rfl|rfl|rfl
    · exact ht
    · exact hd
    · exact const_rep U g hg [b]
    · exact hZ
    · exact hW
    · exact ha
  exact finite_rep U g hg f hf

theorem field_rep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)
    (z:Bits→Word)(hz:Represented U g z)(i:Nat):
    Represented U g (fun x=>nth i (z x)):=
  wrep_closed U g hg (nth i) (nth_rep i) _ hz

def timeField (z:Bits→Word):Bits→Nat:=fun x=>(nth 0 (z x)).length
def strField (z:Bits→Word)(i:Nat):Bits→Car .str:=
  fun x=>markedStr ((nth i (z x)).dropLast)

theorem time_rep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(z:Bits→Word)(hz:Represented U g z):
    TypedRep U g .num (timeField z):=SourceUnaryClosure.length_rep U g hg _ (field_rep U g hg z hz 0)

theorem str_rep (U:Large Bits)(g:Nat→Routine)(hg:Covers g)(z:Bits→Word)(hz:Represented U g z)(i:Nat):
    TypedRep U g .str (strField z i):=
  marked_rep U g (marker_closed U g hg) _ ((marker_closed U g hg).stripRep _ (field_rep U g hg z hz i))

theorem timeField_exact (z:Bits→Word)(x:Bits)(r:NativeReply)(h:parseReply (z x)=some r):
    timeField z x=r.elapsed:=by
  unfold timeField
  rw [←reply_parse_sound _ _ h,(nth_reply r).1]
  simp [unaryBits]

theorem strField_exact (z:Bits→Word)(x:Bits)(i:Nat)(w raw:Word)
    (h:nth i (z x)=w)(hm:unmark w=some raw):(strField z i x).val=w:=by
  unfold strField
  rw [h,unmark_exact hm]
  simp [markedStr,mark]

theorem trace_marked {E F:Word}{t:Nat}{z:Word}(h:checkPackedTrace .decision E F t z=true):
    ∃ raw,unmark z=some raw:=by
  unfold checkPackedTrace at h
  cases hf:unmark F with
  | none=>simp [hf] at h
  | some raw=>
    cases hz:unmark z with
    | none=>simp [hf,unpackTrace,hz] at h
    | some v=>exact ⟨v,rfl⟩

theorem clock_marked {b t d:Nat}{z:Word}(h:checkPackedClock b t d z=true):
    ∃ raw,unmark z=some raw:=by
  cases hmark:unmark z with
  | none=>simp [checkPackedClock,unpackClock,hmark] at h
  | some raw=>exact ⟨raw,rfl⟩

#print axioms reply_parse_sound
#print axioms nth_reply
#print axioms reply_rep
#print axioms time_rep
#print axioms str_rep
#print axioms timeField_exact
#print axioms strField_exact
#print axioms trace_marked
#print axioms clock_marked
end
end A3006
