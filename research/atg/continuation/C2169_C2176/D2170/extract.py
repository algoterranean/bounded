from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2161_C2168/D2162/extract.py'))
b=Path('/tmp/D2162-Object.lean').read_text()
Path('/tmp/D2170-Object.lean').write_text(b+'\n'+p.with_name('DegreeObject.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('D2170 exact historical concatenation complete')
