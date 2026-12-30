from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2145_C2152/D2146/extract.py'))
b=Path('/tmp/D2146-Object.lean').read_text()
Path('/tmp/D2154-Object.lean').write_text(b+'\n'+p.with_name('CapObject.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('D2154 exact historical concatenation complete, retaining D2146 and D2138 controls')
