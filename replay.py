"""Recheck the standalone Lean files with native Lean 4. No download or installation."""
from pathlib import Path
import argparse
import hashlib
import re
import subprocess

base = Path(__file__).resolve().parent
parser = argparse.ArgumentParser()
parser.add_argument('--lean', default='lean', help='path to a native Lean 4 executable')
parser.add_argument('--inventory', action='store_true', help='only list files and hashes, without proof checking')
args = parser.parse_args()
files = ['Finite.lean','Counting.lean','TableSteps.lean','DigitEndpoints.lean']
if not args.inventory:
    subprocess.run([args.lean,'--version'], check=True, cwd=base)
for name in files:
    data=(base/name).read_bytes()
    src=data.decode('utf-8-sig')
    if re.search(r'\b(sorry|admit|axiom|native_decide)\b',src):
        raise ValueError('Unexpected proof shortcut in '+name)
    print(name,hashlib.sha256(data).hexdigest(),flush=True)
    if not args.inventory:
        subprocess.run([args.lean,name], check=True, cwd=base)
print('Inventory only. No Lean checks run.' if args.inventory else 'All four Lean checks exited successfully.')
