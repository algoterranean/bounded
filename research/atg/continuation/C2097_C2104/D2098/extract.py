from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2089_C2096/D2090/extract.py'))
b=Path('/tmp/D2090-Object.lean').read_text()
b=b[:b.index('namespace D2090Controls')]
Path('/tmp/D2098-Object.lean').write_text(b+'\n'+p.with_name('PaidLex.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('exact D2090 source object proofs + original paid lessScan invariant')
