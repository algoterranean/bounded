from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2153_C2160/D2154/extract.py'))
b=Path('/tmp/D2154-Object.lean').read_text()
Path('/tmp/D2162-Object.lean').write_text(b+'\n'+p.with_name('ClockGrowth.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('D2162 exact historical concatenation complete')
