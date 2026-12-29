from pathlib import Path
import runpy
p=Path(__file__).resolve()
runpy.run_path(str(p.parents[2]/'C2081_C2088/D2082/extract.py'))
b=Path('/tmp/D2082-SourceIND.lean').read_text()
b=b[:b.index('namespace D2082Controls')]
Path('/tmp/D2090-Object.lean').write_text(b+'\n'+p.with_name('Order.lean').read_text()+'\n'+p.with_name('Controls.lean').read_text())
print('exact D2082 distinct primitive-L ordinary IND extension + actual derivations')
