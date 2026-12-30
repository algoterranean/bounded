from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2105_C2112/D2106/extract.py'))
b=Path('/tmp/D2106-Object.lean').read_text()
b=b[:b.index('namespace D2106Controls')]
Path('/tmp/D2114-Object.lean').write_text(b+'\n'+p.with_name('EqualityReceipt.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('exact archived object proof with D2106 transfer + equality receipt proof')
