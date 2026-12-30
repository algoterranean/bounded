import PaperIConventionalTrackRead
import PNP.TM.CleanTransducer
namespace ATG.PaperII.GridExtract2469
open PNP.TM PNP.TM.SegmentScan PNP.TM.Tape PNP.Strings
noncomputable section
set_option maxHeartbeats 1500000

inductive Phase where
 | read (p:Fin 12) (m:Fin 3)
 | after (m:Fin 3)
 | seek (m:Fin 3) (finish:Bool)
 | put (m:Fin 3) (finish:Bool)
 | ret (finish:Bool)
 | dropLast | eraseStart | eraseOuter | home
 deriving DecidableEq,Fintype

def pack : Phase ≃ Fin (Fintype.card Phase) := Fintype.equivFin _
def q (p:Phase) := MachineState.running (pack p)
def payload (s:Symbol):Fin 3 := match s with | .zero=>1 | .one=>2 | _=>0
def emit (m:Fin 3):Symbol := if m=1 then .zero else if m=2 then .one else .blank
def bits (m:Fin 3):BitString := if m=1 then [false] else if m=2 then [true] else []

def action (p:Phase) (s:Symbol):Transition (Fintype.card Phase) :=
 match p with
 | .read i m =>
   let next:=if i.val=7 then payload s else m
   if hi:i.val+1<12 then ⟨q (.read ⟨i.val+1,hi⟩ next),.blank,.right⟩
   else ⟨q (.after next),.blank,.right⟩
 | .after m => ⟨q (.seek m (s=.mark)),.mark,.left⟩
 | .seek m endp =>
   if s=.blank then ⟨q (.seek m endp),s,.left⟩ else ⟨q (.put m endp),s,.right⟩
 | .put m endp=>⟨q (.ret endp),emit m,.right⟩
 | .ret endp=>
   if s=.mark then
     if endp then ⟨q .dropLast,.blank,.left⟩ else ⟨q (.read 0 0),.mark,.stay⟩
   else ⟨q (.ret endp),s,.right⟩
 | .dropLast=>
   if s=.blank then ⟨q .dropLast,s,.left⟩ else ⟨q .eraseStart,.blank,.left⟩
 | .eraseStart =>
   if s=.mark then ⟨q .eraseOuter,.blank,.left⟩ else ⟨q .eraseStart,s,.left⟩
 | .eraseOuter=>⟨q .home,.blank,.right⟩
 | .home=>⟨.halted .accept,s,.right⟩

def machine:TM (Fintype.card Phase) :=
 ⟨fun s v=>action (pack.symm s) v,pack (.read 0 0)⟩

theorem trans (p:Phase)(s:Symbol):machine.transition (pack p) s=action p s := by simp [machine]

theorem read_skip (i:Nat)(hi:i<12)(m:Fin 3)(xs left rest:List Symbol)
 (h:i+xs.length<12)(hn:∀ j<xs.length,i+j≠7):
 steps machine ⟨q (.read ⟨i,hi⟩ m),fromRight left (xs++rest)⟩ xs.length=
 ⟨q (.read ⟨i+xs.length,h⟩ m),fromRight (List.replicate xs.length .blank++left) rest⟩ := by
 induction xs generalizing i left with
 | nil=>rfl
 | cons a xs ih=>
   have hi':i+1<12:=by simp at h;omega
   have h0:i≠7:=by simpa using hn 0 (by simp)
   have ha:=step_right machine (pack (.read ⟨i,hi⟩ m)) a .blank
     (q (.read ⟨i+1,hi'⟩ m)) left (xs++rest) (by rw [trans];simp [action,h0,hi'])
   change step machine ⟨q (.read ⟨i,hi⟩ m),fromRight left (a::(xs++rest))⟩=⟨q (.read ⟨i+1,hi'⟩ m),fromRight (.blank::left) (xs++rest)⟩ at ha
   have hb:=ih (i+1) hi' (.blank::left) (by simp at h;omega)
       (fun j hj=>by have he:=hn (j+1) (by simp;omega);omega)
   have hj:steps machine ⟨q (.read ⟨i,hi⟩ m),fromRight left (a::(xs++rest))⟩ (1+xs.length)=
      ⟨q (.read ⟨i+1+xs.length,by simp at h;omega⟩ m),fromRight (List.replicate xs.length .blank++(.blank::left)) rest⟩:=by
      rw [steps_add]
      change steps machine (step machine _) _=_
      simp only [steps];rw [ha,hb]
   simpa [List.length_cons,List.replicate_succ',List.append_assoc,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hj

theorem read_last (m:Fin 3)(s:Symbol)(left rest:List Symbol):
 step machine ⟨q (.read 11 m),fromRight left (s::rest)⟩=
 ⟨q (.after m),fromRight (.blank::left) rest⟩ := by
 exact step_right machine _ _ _ _ _ _ (by rw [trans];rfl)

theorem read_payload (m:Fin 3)(s:Symbol)(left rest:List Symbol):
 step machine ⟨q (.read 7 m),fromRight left (s::rest)⟩=
 ⟨q (.read 8 (payload s)),fromRight (.blank::left) rest⟩ := by
 exact step_right machine _ _ _ _ _ _ (by rw [trans];rfl)

theorem read_column (pre tail left rest:List Symbol)(a:Symbol)
 (hp:pre.length=7)(ht:tail.length=4):
 steps machine ⟨q (.read 0 0),fromRight left (pre++a::tail++rest)⟩ 12=
 ⟨q (.after (payload a)),fromRight (List.replicate 12 .blank++left) rest⟩ := by
 have ht':(tail.drop 3).length=1:=by simp [List.length_drop,ht]
 obtain ⟨last,hlast⟩:=List.length_eq_one_iff.mp ht'
 let ss:=tail.take 3
 have hss:ss.length=3:=by simp [ss,List.length_take,ht]
 have hsplit:tail=ss++[last]:=by
   rw [←hlast]
   exact (List.take_append_drop 3 tail).symm
 rw [hsplit]
 have hread:steps machine ⟨q (.read 0 0),fromRight left (pre++a::(ss++[last])++rest)⟩ 7 =
     ⟨q (.read 7 0),fromRight (List.replicate 7 .blank++left) (a::(ss++[last])++rest)⟩ := by
       simpa [hp] using read_skip 0 (by decide) 0 pre left (a::(ss++[last])++rest) (by omega)
         (fun j hj=>by omega)
 have hpay:=read_payload 0 a (List.replicate 7 .blank++left) ((ss++[last])++rest)
 have htail:=read_skip 8 (by decide) (payload a) ss (.blank::(List.replicate 7 .blank++left)) (last::rest) (by omega)
    (fun j hj=>by omega)
 have htail':steps machine ⟨q (.read 8 (payload a)),fromRight (.blank::(List.replicate 7 .blank++left)) ((ss++[last])++rest)⟩ 3 =
     ⟨q (.read 11 (payload a)),fromRight (List.replicate 3 .blank++(.blank::(List.replicate 7 .blank++left))) (last::rest)⟩ := by
       simpa [hss,List.append_assoc] using htail
 have hend:=read_last (payload a) last (List.replicate 3 .blank++(.blank::(List.replicate 7 .blank++left))) rest
 have hj := PaperI.ConventionalTrack.chain
   (PaperI.ConventionalTrack.chain (PaperI.ConventionalTrack.chain hread (j:=1) hpay) htail') (j:=1) hend
 simpa [←List.replicate_succ,←List.replicate_add,List.append_assoc] using hj

#print axioms read_column
end
end ATG.PaperII.GridExtract2469
