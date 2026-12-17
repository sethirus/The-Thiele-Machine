"""Fetch the registered public inputs into a new directory. Does not run players."""
import argparse
from hashlib import sha256
from pathlib import Path
import re
import subprocess

from instrument import COMMITS, HERE

SOURCES = {
    'engine': ('battlecode/battlecode20', 'engine/src/main'),
    'jsi': ('aled/jsi', None),
    'mvpatel2000': ('mvpatel2000/Battlecode2020', 'src'),
    'rzhan11': ('rzhan11/Battlecode2020', 'src'),
}


def prepare(root):
    root.mkdir()
    for name, (repo, subset) in SOURCES.items():
        dest = root/name
        subprocess.run(['git', 'init', '-q', dest], check=True)
        if subset:
            subprocess.run(['git', 'sparse-checkout', 'set', subset], check=True, cwd=dest)
        subprocess.run(['git', 'fetch', '--depth=1',
                        f'https://github.com/{repo}.git', COMMITS[name]], check=True, cwd=dest)
        subprocess.run(['git', 'checkout', '--detach', 'FETCH_HEAD'], check=True, cwd=dest)

    jars = root/'jars'
    jars.mkdir()
    expected = {Path(p).name: h for h, p in (line.split() for line in (HERE/'jars.sha256').read_text().splitlines())}
    gradle = (root/'engine/engine/build.gradle').read_text().split('testCompile')[0]
    for group, artifact, v in re.findall("group: '([^']+)', name: '([^']+)', version: '([^']+)'", gradle):
        if artifact == 'jsi':  # the snapshot is built from source
            continue
        filename = f'{artifact}-{v}.jar'
        url = f'https://repo.maven.apache.org/maven2/{group.replace(".", "/")}/{artifact}/{v}/{filename}'
        content = subprocess.check_output(['curl', '--max-time', '90', '--fail', '--silent', '--show-error', url])
        if sha256(content).hexdigest() != expected.pop(filename):
            raise ValueError(filename)
        (jars/filename).write_bytes(content)
    if expected:
        raise ValueError(expected)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    prepare(parser.parse_args().root.resolve())
