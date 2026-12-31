import CleanRows3489
namespace ATG.PAResearch.A3489
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525 ATG.PAResearch.L2533 ATG.PAResearch.L2781 ATG.PAResearch.L3229
open ATG.PAResearch.NativeDynamic2957 ATG.PAResearch.Z3379 ATG.PAResearch.Z3387 ATG.PAResearch.Z3395
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380 ATG.PAResearch.D3436 ATG.PAResearch.D3444 ATG.PAResearch.D3452
open ATG.PAResearch.A3369 ATG.PAResearch.A3377 ATG.PAResearch.A3385 ATG.PAResearch.A3401 ATG.PAResearch.A3409
open ATG.PAResearch.ROOT3431 ATG.PAResearch.ROOT3439 ATG.PAResearch.ROOT3447 ATG.PAResearch.ROOT3455 ATG.PAResearch.ROOT3463
open ATG.TwoSorted PaperI.Native PaperI.NativeFormula PaperI.RankFormula
open Arithmetic (feval)
open scoped Classical
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
variable(A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P
local notation "E" => expanded A C

open ATG.PAResearch.A3481


-- A fixed old scratch valuation, with exactly cells above the backwards
-- scanning head replaced by zero. Work 1 is the literal old query.
noncomputable def wipeV3489(V:A.α→A.α)(p mx K U r a B j x:A.α):A.α:=
 if j=A.zero then if leP A x p then V x else A.zero else ClearV A P mx K U r a B j x
noncomputable def fullV3489(V:A.α→A.α)(mx K U r a B j x:A.α):A.α:=
 if j=A.zero then V x else ClearV A P mx K U r a B j x
def CleanFrame3489(q b n T i s p h mx K U r a B out W:A.α)(V:A.α→A.α→A.α):Prop:=
 SFrame A P q b n T i s (A.succ n) W (CountH A p h) V∧
 (M).bit (sOutLen M q b n T i out) W

include P in
theorem cleanStep3489(q0 b0 E0 R0 n T i e W F out p p' h:A.α)
 (phase:Fin 2)(side:Fin 3)(sg w v:Nat)(V V':A.α→A.α→A.α)
 (ctx:CoreCtx3452 A P q0 b0 E0 R0 n T e W F)(ht:ltP A i T)(ho:leP A out T)
 (hsg:sg<2)(hw:w<3)(hv:v<3)(hlegal:phase.val=0∨w≠2)
 (hf:CleanFrame3489 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T i
  (cleanState3489 A P q0 phase.val side.val sg) p h A.zero A.zero A.zero A.zero A.zero A.zero out W V)
 (hW:V A.zero p=num M w)(hV:V (num M 1) h=num M v)
 (hm:(phase.val=0∧w≠2∧p'=A.succ p)∨((phase.val≠0∨w=2)∧A.succ p'=p))
 (hn:∀x,leP A x T→(x=p→V' A.zero x=(if phase.val=0∧w≠2 then num M w else A.zero))∧
      (x≠p→V' A.zero x=V A.zero x))
 (hq:∀x,V' (num M 1) x=V (num M 1) x):
 CleanFrame3489 A P (wrapQ A P q0) ((M).length (A.succ (wrapQ A P q0))) n T (A.succ i)
   (cleanState3489 A P q0 (if phase.val=0∧w≠2 then 0 else 1) side.val sg) p' h A.zero A.zero A.zero A.zero A.zero A.zero out W V':=by
 let x:=cleanOrd3489 A P q0 phase.val side.val sg
 let c:=cleanRow3489 A P q0 phase.val side.val sg w v
 let H:=CountH A p h
 let H':=CountH A p' h
 have hx:ltP A x (coreCnt A P q0):=by
   unfold x cleanOrd3489
   split
   · exact findBound3489 A P q0 side sg hsg
   · exact originOrdinalBound3481 A P q0 side sg hsg
 have hd:ltP A c.d (coreCnt A P q0):=by
   unfold c cleanRow3489
   split
   · exact findBound3489 A P q0 side sg hsg
   · exact originOrdinalBound3481 A P q0 side sg hsg
 have hc:=cleanRows3489 A P (wrapParams A P q0 b0 E0 R0) phase side sg w v hsg hw hv hlegal
 have hout:c.out=A.zero:=by unfold c cleanRow3489;split <;> simp [dynWr]
 have him:c.im=num M 1:=by unfold c cleanRow3489;split <;> simp [dynWr]
 have hHead:∀j,ltP A j (num M 2)→moveI M (H j) (H' j) (dynMv A c j):=by
   intro j hj;rcases finiteTape A P j hj with rfl|rfl
   · rcases hm with ⟨hp,hw2,he⟩|⟨hp,he⟩
     · have hvv:dynMv A c A.zero=num M 2:=by unfold c cleanRow3489;rw [if_pos ⟨hp,hw2⟩];simp [dynMv]
       rw [hvv]
       exact Or.inr (Or.inr ⟨rfl,by rw [scEq3005 A P];simpa [H,H',CountH] using he⟩)
     · have hh:¬(phase.val=0∧w≠2):=by intro h;rcases hp with hp|hp; exact hp h.1;exact h.2 hp
       have hvv:dynMv A c A.zero=A.zero:=by unfold c cleanRow3489;rw [if_neg hh];simp [dynMv]
       rw [hvv]
       exact Or.inl ⟨rfl,Or.inr (by rw [scEq3005 A P];simpa [H,H',CountH] using he.symm)⟩
   · have hh:dynMv A c (num M 1)=num M 1:=by unfold c cleanRow3489;split <;> simp [dynMv,nOneNe A P]
     rw [hh]
     exact Or.inr (Or.inl ⟨zero_add A C _,by simp [H,H',CountH,nOneNe A P]⟩)
 have hNew:∀j z,ltP A j (num M 2)→leP A z T→(z=H j→V' j z=dynWr A c j)∧(z≠H j→V' j z=V j z):=by
   intro j z hj hz;rcases finiteTape A P j hj with rfl|rfl
   · have he:dynWr A c A.zero=(if phase.val=0∧w≠2 then num M w else A.zero):=by
       unfold c cleanRow3489;split <;> simp [dynWr]
     rw [he];simpa [H,CountH] using hn z hz
   · have he:dynWr A c (num M 1)=num M v:=by
       unfold c cleanRow3489;split <;> simp [dynWr,nOneNe A P]
     rw [he]
     constructor
     · intro he;subst z
       rw [hq]
       simpa [H,CountH,nOneNe A P] using hV
     · intro _;exact hq _
 have hs:=silentCoreStep3452 A P q0 b0 E0 R0 n T i e W F (A.succ n) out x (num M 3) (num M w) (num M v) c H H' V V'
    ctx ht hx hd (numeralLt A P 3 4 (by decide)) (numeralLt A P w 3 hw) (numeralLt A P v 3 hv)
    hc hout him hf.1 (by rw [scEq3005 A P];exact le_refl A C _)
    (Or.inr (Or.inl ⟨(scEq3005 A P _).symm,rfl⟩))
    (by simpa [H,CountH,show num M 0=A.zero by rfl] using hW) (by simpa [H,CountH,nOneNe A P] using hV) hHead hNew ho hf.2
 dsimp at hs
 rw [scEq3005 A P] at hs
 have he:c.d=cleanOrd3489 A P q0 (if phase.val=0∧w≠2 then 0 else 1) side.val sg:=by
   by_cases hh:phase.val=0∧w≠2
   · unfold c cleanRow3489;rw [if_pos hh,if_pos hh];rfl
   · unfold c cleanRow3489;rw [if_neg hh,if_neg hh];rfl
 rw [he] at hs
 exact ⟨hs.1,hs.2.1⟩
#print axioms cleanStep3489
end ATG.PAResearch.A3489
