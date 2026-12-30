from pathlib import Path
import runpy
p=Path(__file__).resolve(); old=p.parents[2]/'C2033_C2040/D2034/extract.py'
runpy.run_path(str(old))
base=Path('/tmp/D2034-Object.lean').read_text();base=base[:base.index('namespace D2034Controls')]
g=(p.parents[2]/'C2033_C2040/G2036/FormedReceipt.lean').read_text().split('\n',1)[1]
a=p.with_name('ScanObject.lean').read_text();a=a[a.index('namespace D2042'):]
Path('/tmp/D2042-Object.lean').write_text(base+'\n'+g+'\n'+a)
print('actual G2036 formed Code + D2034 historical nonempty Ax combined')
gexp=(p.parents[2]/'C2033_C2040/G2036/Export.lean').read_text().split('\n',1)[1]
# Extract exact AST serialization functions only, not its separate IO action.
gexp=gexp[:gexp.index('def exportCodes')]+"\nend\nend ATG.G2036\n"
exp=p.with_name('Export.lean').read_text();exp=exp[exp.index('namespace D2042Export'):]
with Path('/tmp/D2042-Object.lean').open('a') as fh:fh.write('\n'+gexp+'\n'+exp)
