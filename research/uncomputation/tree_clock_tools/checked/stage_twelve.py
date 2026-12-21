"""Run the twelve-place check in stages on machines with a time limit.

Every step still comes from check_twelve.main: the meter, the tables and
their counts, the module order, the assumption reports and the final coqchk
command. A stage stops before a named step and records a digest of every
source and compiled file in its directory. A later stage refuses a compiled
file or a source that differs from that record, regenerates and recounts the
tables itself, and compiles only what is missing. The last stage runs coqchk
on the whole set.

Progress CI uses the stages. Sign-off still runs check_twelve.py in one
process.
"""
import argparse
from contextlib import contextmanager
import hashlib
import json
from pathlib import Path

if __package__:
    from . import check_ten, check_twelve
else:
    import check_ten
    import check_twelve

RECORD = "stage.json"
METER = check_ten.HERE.parents[3] / "coq/kernel/nfi/UniversalCertificationCost.v"
# A stage can stop only before a step that main runs one at a time.
STOPS = ("SlipPool", "Split12", "Sides12", "ReadySplit12", "Compact12", "Final12", "coqchk")
PATCHED = ("TemporaryDirectory", "build_meter", "compile_module", "run")


class Pause(Exception):
    pass


def digest(path):
    with open(path, "rb") as handle:
        return hashlib.file_digest(handle, "sha256").hexdigest()


def load(work):
    record = work / RECORD
    kept = json.loads(record.read_text()) if record.exists() else {}
    compiled = {path.name for path in work.glob("*.vo")}
    recorded = {name for name in kept if name.endswith(".vo")}
    if compiled != recorded:
        raise ValueError(f"Compiled files do not match the record: {sorted(compiled ^ recorded)}")
    for name in sorted(recorded):
        if digest(work / name) != kept[name]:
            raise ValueError(f"{name} differs from the recorded stage")
    return kept


def stage(work, stop=None):
    """Continue main in work. Return True once coqchk has passed."""
    if stop is not None and stop not in STOPS:
        raise ValueError(f"Cannot stop before {stop}")
    work = Path(work)
    work.mkdir(parents=True, exist_ok=True)
    kept = load(work)
    original = {name: getattr(check_twelve, name) for name in PATCHED}

    def same_source(name, source):
        if kept.get(f"{name}.v") != digest(source):
            raise ValueError(f"{name}.v differs from the recorded stage")
        print("Kept", name, flush=True)

    @contextmanager
    def directory(**_):
        yield str(work)

    def meter(target):
        if f"{METER.stem}.vo" in kept:
            return same_source(METER.stem, METER)
        return original["build_meter"](target)

    def module(target, name, reports, generated=False):
        if name == stop:
            raise Pause(name)
        if f"{name}.vo" not in kept:
            return original["compile_module"](target, name, reports, generated)
        if generated:
            source = work / f"{name}.v"
        else:
            source = check_ten.FLOORS if name == check_ten.FLOORS.stem else check_ten.HERE / f"{name}.v"
        same_source(name, source)
        return name

    def audit(command, **options):
        if stop is not None:
            raise Pause("coqchk")
        return original["run"](command, **options)

    patches = dict(zip(PATCHED, (directory, meter, module, audit)))
    for name, value in patches.items():
        setattr(check_twelve, name, value)
    try:
        check_twelve.main()
    except Pause as pause:
        files = [*work.glob("*.v"), *work.glob("*.vo")]
        kept.update({path.name: digest(path) for path in files})
        (work / RECORD).write_text(json.dumps(kept, indent=0, sort_keys=True) + "\n")
        print(f"Stage recorded before {pause}. Nothing is certified yet.", flush=True)
        return False
    finally:
        for name, value in original.items():
            setattr(check_twelve, name, value)
    return True


def main():
    parser = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("work", type=Path)
    parser.add_argument("--until", choices=STOPS)
    args = parser.parse_args()
    stage(args.work, args.until)


if __name__ == "__main__":
    main()
