"""Exact static branches in the order of D3364 oldDispatch split_ifs."""
from pathlib import Path
P=Path(__file__).resolve().parent
header='''import StaticBase3396
import PhaseBound3385
namespace ATG.PAResearch.D3396
open PNP.Meta.PA ATG.PAResearch.L2517 ATG.PAResearch.L2525
open ATG.PAResearch.L2781 ATG.PAResearch.NativeDynamic2957
open ATG.PAResearch.D3356 ATG.PAResearch.D3364 ATG.PAResearch.D3372 ATG.PAResearch.D3380
open ATG.PAResearch.D3388 ATG.PAResearch.A3385
open Arithmetic (feval teval)
set_option maxRecDepth 15000
set_option maxHeartbeats 1500000
set_option linter.unusedSimpArgs false
variable (A:Arithmetic.{0})(P:ModelsPA A)
local notation "C" => core_of_literal_PA A P
local notation "M" => actual_PA_words A P

'''
# 'no' is exact reject, z is p=0 boundary, remaining (target phase, target finite slot)
B={
0:[(0,'slot+1'),(6,'0')],
1:[(2,'0'),'no'],
2:[(3,'0'),(2,'0')],
3:[(3,'slot+1'),(7,'0')],
4:[(9,'15*slot+3*(readSlot3364 slot).1+2')],
6:['zero',(6,'0')],
7:[(4,'slot'),(7,'slot')],
8:[(5,'slot'),(8,'slot')],
9:[(10,'slot/15'),(9,'slot-1')],
10:[(9,'15*slot+14'),(11,'slot'),'no'],
11:[(12,'slot')],
12:[(13,'2*slot+w'),'no'],
14:[(15,'15*slot+3*slot+2')],
15:[(16,'slot/15'),(15,'slot-1')],
16:[(15,'15*slot+14'),(17,'slot'),'no'],
17:[(18,'slot')],
21:[(22,'15*(slot/30)+3*(slot/30)+2'),'no',(21,'slot-1'),(23,'slot/30')],
22:[(23,'slot/15'),(22,'slot-1')],
23:[(25,'slot'),'no'],
24:[(14,'slot+1'),(26,'0')],
25:[(24,'slot'),(25,'slot')]
}
def bound(b,indent='  '):
    if b=='no':return indent+'· exact leafTerm A P ρ 1 _ _ _ _ (by decide)\n'
    if b=='zero':return indent+'· exact leafDest3388 A P ρ _ _ _ _ _ (zeroBoundary3388 A P ρ side hs hp hq)\n'
    i,slot=b
    # explicit known target phase and finite slot; no metavariable search
    return indent+f'· exact leafLive A P ρ _ _ _ _ _ (stBound A P ρ ⟨side,hs⟩ ⟨{i},by decide⟩ ({slot}) ⟨by simp [slotCount3364,slotRad3364] <;> omega,hp⟩)\n'
def th(i):
    hp='ρ 7=A.zero' if i in (0,6) else 'ltP A (ρ 7) (ρ 8)' if i<14 else 'ltP A (ρ 7) (A.mul (num M 972) (ρ 8))'
    s=f'''include P in
theorem phase{i:02d}Dest3396(ρ:A.Env)(side slot w v:Nat)
    (hs:side<3)(hslot:slot<slotCount3364 {i})(hw:w<3)(hv:v<3)
    (hq:ltP A A.zero (ρ 8))(hp:{hp}):
    DestLegal3388 A P ρ (oldDispatch3364 side {i} slot w v):=by
  simp only [oldDispatch3364,Id.run,pure]
  simp [slotCount3364,slotRad3364] at hslot
'''
    if i==4:s+='  have htrack:=readTrackBound3388 slot\n'
    s+='  split_ifs\n'+bound('no')
    if i in (18,19,20):
        j='slot' if i in (18,19) else '(6+slot)'
        s+=f'  · apply branchDest3388 A P ρ {j}\n    intro a ha\n'
        if i==20:
            s+='    split_ifs\n'+bound((25,'slot'),'    ')+bound((21,'30*slot+15*(a/2)+14'),'    ')
        else:
            # no inner split; remove bullet at beginning of direct conclusion
            s+=bound((i+1,'slot'),'    ').replace('    ·','   ',1)
    else:
        s+=''.join(bound(b)for b in B[i])
    return s+f'\n#print axioms phase{i:02d}Dest3396\n'
for name,phases in [('ReadA3396',[0,1,2,3,4,6,7,8,9]),('ReadB3396',[10,11,12]),('WriteA3396',[14,15,16,17,18,19,20]),('WriteB3396',[21,22,23,24,25])]:
    (P/(name+'.lean')).write_text(header+'\n'.join(map(th,phases))+'\nend ATG.PAResearch.D3396\n')
