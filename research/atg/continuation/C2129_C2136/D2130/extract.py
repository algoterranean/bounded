from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2121_C2128/D2122/extract.py'))
b=Path('/tmp/D2122-Object.lean').read_text()
b=b[:b.index('namespace D2122Controls')]
Path('/tmp/D2130-Object.lean').write_text(b+'\n'+p.with_name('ResolutionSound.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('exact source receipt proofs + global actual resolution soundness')
