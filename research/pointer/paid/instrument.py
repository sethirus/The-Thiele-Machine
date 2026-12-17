"""Build a separate tracing copy. Supply a directory with the pinned dependencies."""
import argparse
import re
import shutil
import subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
COMMITS = {
    'engine': '7618f6be7d12da39f2e6e25801e578f1fecfbd86',
    'jsi': 'fc57cd1b22935532220af02bc547704684eb02bc',
    'mvpatel2000': '554943ef8a5baaec6b1c16b7c646d010d1555ba6',
    'rzhan11': '3cc4b50d41b663b05ce81d45c513b0b3564b36ca',
}
BOTS = ('hades', 'kryptonite')
COMMANDS = {
    'move', 'buildRobot', 'mineSoup', 'depositSoup', 'digDirt', 'depositDirt',
    'pickUpUnit', 'dropUnit', 'shootUnit', 'disintegrate', 'resign', 'submitTransaction',
}


def once(text, before, after):
    if text.count(before) != 1:
        raise ValueError(before)
    return text.replace(before, after)


def controller(text):
    recorded = set()

    def log(method):
        name, args = method.groups()
        if name in ('setIndicatorLine', 'setIndicatorDot') or 'boolean checkConditions' in args:
            return method[0]
        if name in recorded:
            raise ValueError(name)
        recorded.add(name)
        params = ''.join(', ' + arg.split()[-1] for arg in args.split(',') if arg)
        return method[0] + (
            '\n        ReceiptTrace.command(getRoundNum(), getTeam(), getID(), "' + name + '"' + params + ');'
        )

    text = re.sub(r'public void (\w+)\(([^)]*)\)[^{]*\{', log, text)
    if recorded != COMMANDS:
        raise ValueError(recorded ^ COMMANDS)
    pay = 'gameWorld.getTeamInfo().adjustSoup(getTeam(), -cost);'
    text = once(text, pay, 'int funds = gameWorld.getTeamInfo().getSoup(getTeam());\n        ' + pay)
    posted = 'gameWorld.associateTransaction(transaction, getTeam());'
    text = once(text, posted, posted + '\n        ReceiptTrace.paid(getRoundNum(), getTeam(), getID(), '
                'transaction, funds - gameWorld.getTeamInfo().getSoup(getTeam()));')
    return once(text, 'return transactions;',
                'ReceiptTrace.read(getRoundNum(), getTeam(), getID(), roundNumber, transactions);\n'
                '        return transactions;')


def build(root):
    for name, sha in COMMITS.items():
        actual = subprocess.check_output(['git', 'rev-parse', 'HEAD'], cwd=root/name, text=True)
        if actual.strip() != sha or subprocess.check_output(
                ['git', 'status', '--porcelain', '--ignored'], cwd=root/name):
            raise ValueError(f'Expected clean {name} at {sha}')
    subprocess.run(['sha256sum', '-c', HERE/'jars.sha256'], cwd=root, check=True)
    jdk = root/'jdk'
    out = root/'instrumented'
    out.mkdir()
    main = out/'src'
    shutil.copytree(root/'engine/engine/src/main', main)
    world = main/'battlecode/world'
    shutil.copyfile(HERE/'ReceiptTrace.java', world/'ReceiptTrace.java')
    rc = world/'RobotControllerImpl.java'
    rc.write_text(controller(rc.read_text()))
    game = world/'GameWorld.java'
    code = once(game.read_text(), 'blockchain.add(block);',
                'blockchain.add(block);\n        ReceiptTrace.block(currentRound, block);')
    game.write_text(once(code, 'this.processEndOfRound();',
                         'this.processEndOfRound();\n            ReceiptTrace.finish(currentRound);'))
    sources = (root/'jsi/src/main/java', main)
    players = (root/'mvpatel2000/src/hades', root/'rzhan11/src/kryptonite')
    for paths, dest, cp in ((sources, 'classes', 'jars/*:jdk/lib/tools.jar'),
                            (players, 'players', 'instrumented/classes')):
        (out/dest).mkdir()
        files = sorted(f for path in paths for f in path.rglob('*.java'))
        subprocess.run([jdk/'bin/javac', '-encoding', 'UTF-8', '-proc:none', '-cp', cp,
                        '-d', out/dest, *files], cwd=root, check=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('root', type=Path)
    build(parser.parse_args().root.resolve())
