from pathlib import Path
here=Path(__file__).resolve().parent
p=here.parents[1]/'C2153_C2160/ROOT2159/CanonicalObject.lean'
s=p.read_text().splitlines()
# Exact previous pure-logic proof bodies, switching only source namespace;
# all constructors in both Derives share these natural-deduction rules.
s='\n'.join(line for line in s if not line.startswith(('import ','#print axioms')))
s=s.replace('ROOT2159','ROOT2167Logic').replace('ATG.BinaryPVProof\n','ATG.BinaryPVProofWithIND\n')
Path('/tmp/ROOT2167-logic.lean').write_text(s+'\n')
