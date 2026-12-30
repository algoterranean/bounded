from pathlib import Path
import runpy
here=Path(__file__).resolve().parent
prior=here.parents[1]/'C2153_C2160/R2153'
runpy.run_path(str(prior/'extract.py'))
old=Path('/tmp/R2153.lean').read_text()
p=(here.parents[1]/'C2145_C2152/R2145/Transport.lean').read_text()
old+='\nnamespace R2145\nopen ATG.BinaryPVFormation R2121\n'+p[p.index('def bnum'):p.index('def readBit')]+p[p.index('theorem payloadCap'):p.index('theorem lengthCap_exact')]+'\nend R2145\n'
Path('/tmp/R2161.lean').write_text(old+(here/'Pack.lean').read_text())
