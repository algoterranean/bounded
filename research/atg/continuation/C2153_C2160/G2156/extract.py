"""Exact historical PaperI.Native row parser and config transition blocks."""
from pathlib import Path
p=Path(__file__).resolve().parents[3]/'formalization/PaperI.lean'
# parents [0]=G2156, [1]=C2153_C2160, [2]=continuation, [3]=atg
s=p.read_text()
a=s.index('namespace Native\n\nabbrev Bits')
b=s.index('\nend Native',a)+len('\nend Native')
t=s.index('namespace Native\n\nstructure Config',b)
u=s.index('\ntheorem invalid_frozen',t)
out='import Std\nnamespace ATG.PaperI\n'+s[a:b]+'\n'+s[t:u]+'\nend Native\nend ATG.PaperI\n'
Path('/tmp/G2156base.lean').write_text(out)
