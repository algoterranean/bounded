"""Emit exact small physical Cert for unchanged Lean searchCert cross-check."""
from pathlib import Path
import controls as c
D=Path(__file__).resolve().parent
E=c.prev.constant_table([1,0]);f=[];d=1
wire=c.cert(E,d,f)
assert c.checkcert(E,d,f,wire)==[1,0]
# Includes malformed clock/trace checks from independent encoder.
for name,bits in [('cross-code.bits',E),('cross-input.bits',c.Q.mark(f)),('cross-cert.bits',wire)]:
    (D/name).write_bytes(bytes(bits))
print('cross fixture raw code',len(E),'certificate',len(wire),'output 10')
