"""Read-only verification of the extracted local Goldbach package (Python 3.10+)."""
from pathlib import Path
import json, hashlib, sys
base = Path(__file__).resolve().parent
catalog = base / 'SHA256清单.json'
manifest = json.loads(catalog.read_text(encoding='utf-8'))
items = manifest['files']
def demand(ok, msg):
    if not ok:
        raise SystemExit(msg)
def sha(payload):
    return hashlib.sha256(payload).hexdigest()
for rel, item in items.items():
    path = (base / rel).resolve()
    demand(path.is_relative_to(base) and path.is_file(), 'Not a regular file under package ' + rel)
    payload = path.read_bytes()
    demand(len(payload)==item['bytes'] and sha(payload)==item['sha256'], 'Digest mismatch ' + rel)
entries = sorted(x for x in items if x.endswith('/lean/Conjectures/Goldbach/FocusShortPoorCount.lean'))
needle = (base/'F01/核验/冻结命题.txt').read_bytes()
demand(sha(needle)=='8dfb4e5171db7d8d4a930a5b6615e48db7a73baa70a73cf89d329d256ea6a183','Frozen proposition mismatch')
for rel in entries:
    data = (base/rel).read_bytes()
    decl = b'theorem Conjectures.Goldbach.FocusShortPoorCount : ('+needle+b') := by'
    demand(data.count(decl)==1, 'Frozen entry differs ' + rel)
demand('F01/lean/Conjectures/Goldbach/FocusShortPoorCount.lean' in entries,'Missing F01')
demand(items['F01/lean/Conjectures/Goldbach/FocusShortPoorCount.lean']['sha256']=='6c1f0eb700ffb931443652161f89263eb989eacbd177bf10c436a6c7122ca239','Main proof version mismatch')
print(json.dumps({'file_integrity':'PASS','files_checked':len(items),'F01_exact_declarations':len(entries),
                  'note':'Byte and statement audit only. See Lean receipts for proof verification.'},indent=2))
