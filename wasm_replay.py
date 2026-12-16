"""Optional offline Lean 4 replay via a pinned lean4-wasm tarball and Node.js."""
import argparse
import base64
import hashlib
from pathlib import Path
import shutil
import subprocess
import tarfile
import tempfile

HERE = Path(__file__).resolve().parent
DIGEST = 'fwsXryqKhZjiebUFqqXghk2kDgZynYYB2KyEr3HJ1p5Z2y7iq7QKzOkKVGY5UKqqHb3jjBs0j69HdC657ORfCQ=='

def run():
    ap = argparse.ArgumentParser()
    ap.add_argument('tarball',type=Path)
    ap.add_argument('proofs',nargs='*')
    ap.add_argument('--prepare-only',action='store_true')
    args=ap.parse_args()
    with args.tarball.open('rb') as fp:
        digest=hashlib.file_digest(fp,'sha512').digest()
    if digest!=base64.b64decode(DIGEST):
        raise ValueError('Expected the original npm lean4-wasm 0.0.0 archive')
    with tempfile.TemporaryDirectory() as temp:
        with tarfile.open(args.tarball) as tf:
            tf.extractall(temp,filter='data')
        root=Path(temp)/'package'
        with tarfile.open(root/'lean-lib.tar.gz') as tf:
            tf.extractall(root/'lib',members=(m for m in tf if m.isfile() and '._' not in m.name),filter='data')
        js=(root/'lean.js').read_text(encoding='utf8')
        start=js.index('FS.mount(NODEFS,{root:"/home"')
        finish=js.index('}else{function mkdirSafe',start)
        js=js[:start]+"FS.chdir('/work')"+js[finish:]
        js=js.replace('path=__filename}', 'path="/work/bin/lean"}')
        stub=(HERE/'launcher.js.in').read_text()
        for name in args.proofs or ['Finite','Counting','TableSteps','DigitEndpoints']:
            if not name.isalpha() or not name.isascii():
                raise ValueError(name)
            shutil.copyfile(HERE/(name+'.lean'),root/(name+'.lean'))
            runner=root/'check.cjs'
            runner.write_text(stub.replace('SOURCE.lean',name+'.lean')+js,encoding='utf8')
            print(name, hashlib.sha256(runner.read_bytes()).hexdigest(),flush=True)
            if not args.prepare_only:
                subprocess.run(['node','--max-old-space-size=5000','check.cjs','-j1','/work/'+name+'.lean'],cwd=root,check=True)

if __name__=='__main__':
    run()
