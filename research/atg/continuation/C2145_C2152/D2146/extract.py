from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2137_C2144/D2138/extract.py'))
b=Path('/tmp/D2138-Object.lean').read_text()
Path('/tmp/D2146-Object.lean').write_text(b+'\n'+p.with_name('BaseComplete.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('D2146 exact historical concatenation complete, retaining D2138 evaluator controls')
