import GridCompact2469
namespace ATG.PaperII.GridExtract2469
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape PNP.Strings
open PaperI.ConventionalTrack
open PNP.Intuitionistic.SATArithmetic.BlockMachine
noncomputable section
set_option maxHeartbeats 2500000

theorem return_cursor_local (w:BitString)(N:Nat)(rest:List Symbol):
 step machine ⟨q (.ret false),fromRight (frame w N) (.mark::rest)⟩=
 ⟨q (.read 0 0),fromRight (frame w N) (.mark::rest)⟩ := by
 simp [step,fromRight,q,trans,action,Tape.read,Tape.write,applyMove]

theorem return_end_local (w:BitString)(N:Nat):
 step machine ⟨q (.ret true),fromRight (frame w N) [.mark]⟩=
 ⟨q .dropLast,fromLeft (frame w N) [.blank]⟩ :=
 step_left machine _ _ _ _ _ _ (by rw [trans];rfl)


def flagOf (c:Column)(i:Fin 6):Symbol:=bitToSymbol (c i).flag
def valOf (c:Column)(i:Fin 6):Symbol:=symbolOfCode (c i).value
def pre (c:Column)(first:Symbol):List Symbol:=
 [first,valOf c 0,flagOf c 1,valOf c 1,flagOf c 2,valOf c 2,flagOf c 3]
def post (c:Column):List Symbol:=slotSymbols (c 4)++slotSymbols (c 5)
def columnWord (c:Column)(first:Symbol):List Symbol:=pre c first++valOf c 3::post c
theorem columnWord_exact (c:Column):columnWord c (flagOf c 0)=columnSymbols c := rfl
theorem pre_len (c:Column)(s:Symbol):(pre c s).length=7:=rfl
theorem post_len (c:Column):(post c).length=4:=rfl
def outBits (cols:List Column):BitString:=cols.flatMap (fun c=>bits (payload (valOf c 3)))

theorem frame_extend_blanks (w:BitString)(p:Nat):
 List.replicate 12 .blank++frame w p=frame w (p+12):=by
 unfold frame; rw [←List.append_assoc,←List.replicate_add,Nat.add_comm 12 p]

theorem bits_length (m:Fin 3):(bits m).length≤1:=by
 fin_cases m <;> decide

/-- The machine actually processes every column, removes all original
grid data, and reports the decoded output at the left of the erased
region, with the final cursor on the first blank left of the erased
right boundary. The step bound is quadratic in grid length. -/
theorem consume (c:Column)(cs:List Column)(first:Symbol)(w:BitString)(p:Nat):
 ∃ k N,k≤(cs.length+1)*(2*p+24*(cs.length+1)+40) ∧
   N≤p+12*(cs.length+1) ∧
   steps machine ⟨q (.read 0 0),fromRight (frame w p) (columnWord c first++gridSymbols cs++[.mark])⟩ k=
     ⟨q .dropLast,fromLeft (frame (w++outBits (c::cs)) N) [.blank]⟩ := by
 induction cs generalizing c first w p with
 | nil=>
   let m:=payload (valOf c 3)
   let N:=p+12-(bits m).length
   have hr:=read_column (pre c first) (post c) (frame w p) [.mark] (valOf c 3) (pre_len _ _) (post_len _)
   have hr':steps machine ⟨q (.read 0 0),fromRight (frame w p) (columnWord c first++gridSymbols []++[.mark])⟩ 12=
      ⟨q (.after m),fromRight (frame w (p+12)) [.mark]⟩ := by
     simpa [columnWord,gridSymbols,m,frame_extend_blanks,List.append_assoc] using hr
   have ha:=append_run w (p+11) m .mark []
   have ha':steps machine ⟨q (.after m),fromRight (frame w (p+12)) [.mark]⟩ (2*(p+11)+4)=
     ⟨q (.ret true),fromRight (frame (w++bits m) N) [.mark]⟩ := by
       simpa [N] using ha
   have hret:=return_end_local (w++bits m) N
   have hj:=PaperI.ConventionalTrack.chain (PaperI.ConventionalTrack.chain hr' ha') (j:=1) hret
   refine ⟨12+(2*(p+11)+4)+1,N,by simp <;>omega,by simp [N] <;>omega,?_⟩
   simpa [outBits,m] using hj
 | cons d cs ih=>
   let m:=payload (valOf c 3)
   let N:=p+12-(bits m).length
   let rest:=valOf d 0::flagOf d 1::valOf d 1::flagOf d 2::valOf d 2::flagOf d 3::valOf d 3::post d++gridSymbols cs++[.mark]
   have he:columnSymbols d++gridSymbols cs++[.mark]=flagOf d 0::rest:=rfl
   have he':columnWord d .mark++gridSymbols cs++[.mark]=.mark::rest:=rfl
   have hflag:flagOf d 0≠.mark:=by unfold flagOf;cases (d 0).flag <;>decide
   have hr:=read_column (pre c first) (post c) (frame w p) (flagOf d 0::rest) (valOf c 3) (pre_len _ _) (post_len _)
   have hr':steps machine ⟨q (.read 0 0),fromRight (frame w p) (columnWord c first++gridSymbols (d::cs)++[.mark])⟩ 12=
      ⟨q (.after m),fromRight (frame w (p+12)) (flagOf d 0::rest)⟩ := by
     have hg:gridSymbols (d::cs)++[.mark]=flagOf d 0::rest:=by
       change (columnSymbols d++gridSymbols cs)++[.mark]=_;exact he
     rw [List.append_assoc,hg]
     simpa [columnWord,m,frame_extend_blanks,List.append_assoc] using hr
   have ha:=append_run w (p+11) m (flagOf d 0) rest
   have ha':steps machine ⟨q (.after m),fromRight (frame w (p+12)) (flagOf d 0::rest)⟩ (2*(p+11)+4)=
     ⟨q (.ret false),fromRight (frame (w++bits m) N) (.mark::rest)⟩:=by
       simpa [N,hflag] using ha
   have hret:=return_cursor_local (w++bits m) N rest
   obtain ⟨k,N',hk,hN',hnext⟩:=ih d .mark (w++bits m) N
   rw [he'] at hnext
   have hj:=PaperI.ConventionalTrack.chain (PaperI.ConventionalTrack.chain
      (PaperI.ConventionalTrack.chain hr' ha') (j:=1) hret) hnext
   have hN:N≤p+12:=Nat.sub_le _ _
   refine ⟨12+(2*(p+11)+4)+1+k,N',?_,?_,?_⟩
   · let r:=cs.length+1
     have h0:k≤r*(2*N+24*r+40):=hk
     have h1:r*(2*N+24*r+40)≤r*(2*p+24*(r+1)+40):=
       Nat.mul_le_mul_left _ (by omega)
     change 12+(2*(p+11)+4)+1+k≤(r+1)*(2*p+24*(r+1)+40)
     rw [Nat.add_mul,Nat.one_mul]
     omega
   · change N'≤p+12*(cs.length+1+1)
     have h1:N'≤N+12*(cs.length+1):=hN'
     rw [Nat.mul_add,Nat.mul_one];omega
   · simpa [outBits,m,List.append_assoc] using hj

theorem outBits_length (cols:List Column):(outBits cols).length≤cols.length := by
 induction cols with
 | nil=>rfl
 | cons c cs ih=>
   simp only [outBits,List.flatMap_cons,List.length_append,List.length_cons] at *
   have h:=bits_length (payload (valOf c 3))
   omega

#print axioms consume
end
end ATG.PaperII.GridExtract2469
