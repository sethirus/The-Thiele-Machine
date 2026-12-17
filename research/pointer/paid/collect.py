"""Run amendment 5 in private local JVMs. Requires the pinned instrumented build."""
import argparse
import subprocess
from pathlib import Path

from instrument import BOTS


def run(root, directory, side, name, target=0, probe='none'):
    out = directory/name
    opts = {
        'bc.server.mode': 'headless', 'bc.server.websocket': 'false',
        'bc.server.wait-for-client': 'false', 'bc.engine.enable-profiler': 'false',
        'bc.server.robot-player-to-system-out': 'true',
        'bc.game.maps': 'ALandDivided', 'bc.server.save-file': str(out)+'.bc20',
        'sample.path': str(out)+'.tsv', 'sample.target': target, 'sample.probe': probe,
    }
    for i, slot in enumerate('ab'):
        opts[f'bc.game.team-{slot}'] = BOTS[i ^ side]
        opts[f'bc.game.team-{slot}.url'] = str(root/'instrumented/players')
    with open(str(out)+'.log', 'xb') as log:
        proc = subprocess.run(
            [root/'jdk/bin/java', '-Xmx384m', '-XX:ActiveProcessorCount=2',
             *(f'-D{k}={v}' for k, v in opts.items()),
             '-cp', 'instrumented/classes:jars/*:instrumented/src',
             'battlecode.server.Main', '-c=-'],
            env={'HOME': str(directory), 'LANG': 'C.UTF-8'}, cwd=root,
            stdin=subprocess.DEVNULL, stdout=log, stderr=subprocess.STDOUT, timeout=180,
        )
    trace = Path(str(out)+'.tsv')
    if proc.returncode or not trace.exists():
        raise RuntimeError(f'Inspect {out}.log')
    lines = trace.read_text().splitlines()
    if not lines or lines[-1] != 'E 30':
        raise RuntimeError(f'Incomplete match {out}')
    print(name, len(lines), flush=True)
    return lines


def collect(root, directory):
    directory.mkdir()
    for side in range(2):
        prefix = str(side)+'-'
        base = run(root, directory, side, prefix+'control')
        if base != run(root, directory, side, prefix+'repeat'):
            raise RuntimeError('Unstable controls')
        target = {}
        received = set()
        for line in base:
            fields = line.split()
            if fields[0] == 'P' and int(fields[1]) <= 12 and len(target) < 8:
                target[fields[4]] = fields[2]
            if fields[0] == 'R':
                received.update(k for k in fields[5:] if k in target and fields[2] != target[k])
        for key in sorted(received, key=int):
            for probe in ('message', 'fee'):
                run(root, directory, side, prefix+key+'-'+probe, key, probe)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    collect(args.root.resolve(), args.output.resolve())
