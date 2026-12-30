from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2097_C2104/D2098/extract.py'))
b=Path('/tmp/D2098-Object.lean').read_text()
b=b[:b.index('namespace D2098Controls')]
f=p.parents[3]/'formalization'
q=(f/'BinaryPVProof.lean').read_text()
base=q[q.index('abbrev Sub'):q.index('def envSub')]+q[q.index('def pindBase'):q.index('theorem context_cons')]
base='\nnamespace ATG.BinaryPVProof\nopen ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms\n'+base+'\nend ATG.BinaryPVProof\n'
r=(f/'BinaryPVInheritedInduction.lean').read_text()
v=(f/'PaperIIBinaryPrintedAxioms1072.lean').read_text()
base+="\nnamespace D2106.Archived\nopen ATG ATG.BinaryPVFormation ATG.BinaryPVFOL ATG.BinaryPVProof ATG.BinaryPVOpenInduction ATG.BinaryPVBaseAxioms ATG.BinaryPVDefiningAxioms ATG.BinaryPVBoundedInduction ATG.PaperII.BinaryPrintedAxioms1072\n"
base+=r[r.index('def ordinaryParent'):r.index('theorem successor_env')]+r[r.index('def closeAll :'):r.index('theorem closeAll_true')]
base+=v[v.index('inductive PrintedAx'):v.index('theorem closeAll_derives')]
base+="\nend D2106.Archived\n"
Path('/tmp/D2106-Old.lean').write_text(base)
Path('/tmp/D2106-Object.lean').write_text(b+'\n'+base+'\n'+p.with_name('PrintedTransfer.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('literal archived historical BinaryPVProof syntax/Derives restored alongside distinct source-IND extension')
