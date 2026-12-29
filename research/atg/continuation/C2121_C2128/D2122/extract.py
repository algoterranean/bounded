from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2113_C2120/D2114/extract.py'))
b=Path('/tmp/D2114-Object.lean').read_text()
b=b[:b.index('namespace D2114Controls')]
Path('/tmp/D2122-Object.lean').write_text(b+'\n'+p.with_name('SatClock.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('exact original source receipt proof + paid literal and clock transport')
