"""The staged twelve-place run follows check_twelve.main and refuses changed files."""
import json
from pathlib import Path
from shutil import copyfile
import sys

import pytest

ROOT = Path(__file__).resolve().parents[1]
CHECKED = ROOT / "research/uncomputation/tree_clock_tools/checked"
sys.path.insert(0, str(ROOT / "scripts"))
sys.path.insert(0, str(CHECKED))

import check_closure as gate  # noqa: E402
import check_ten  # noqa: E402
import check_twelve  # noqa: E402
import stage_twelve  # noqa: E402


@pytest.fixture
def lab(monkeypatch):
    """Stand-ins for coqc and coqchk. They log each call in order."""
    log, grid = [], {"cell": "(Some 1)"}

    def compiled(work, name):
        (Path(work) / f"{name}.vo").write_text(f"compiled {name}\n")
        log.append(name)
        return name

    def meter(work):
        copyfile(stage_twelve.METER, Path(work) / stage_twelve.METER.name)
        compiled(work, stage_twelve.METER.stem)

    def tables(work):
        for prefix, count in (("Offers", check_twelve.OFFER_MODULES), ("G", check_twelve.GRID_MODULES)):
            for index in range(count):
                (work / f"{prefix}{index}.v").write_text(f"{prefix} {index} {grid['cell']}\n")
        for name in ("SlipPool", "Split12", "Sides12"):
            (work / f"{name}.v").write_text(f"{name} {grid['cell']}\n")

    def module(work, name, reports, generated=False):
        if not generated:
            source = check_ten.FLOORS if name == check_ten.FLOORS.stem else check_ten.HERE / f"{name}.v"
            copyfile(source, work / f"{name}.v")
        return compiled(work, name)

    def audit(command, **options):
        log.append(("coqchk", tuple(command), options["cwd"]))

    monkeypatch.setattr(check_twelve, "build_meter", meter)
    monkeypatch.setattr(check_twelve, "tables", tables)
    monkeypatch.setattr(check_twelve, "compile_module", module)
    monkeypatch.setattr(check_twelve, "run", audit)
    return log, grid


def test_three_stages_do_what_one_run_does(lab, tmp_path, monkeypatch, capsys):
    log, _ = lab
    work = tmp_path / "staged"
    assert stage_twelve.stage(work, "Compact12") is False
    first = list(log)
    assert first[0] == stage_twelve.METER.stem and first[-1] == "ReadySplit12"
    assert "Nothing is certified yet" in capsys.readouterr().out
    record = json.loads((work / stage_twelve.RECORD).read_text())
    assert {path.name for path in work.glob("*.vo")} == {name for name in record if name.endswith(".vo")}

    # Only compiled files and the record travel to the next job.
    for source in work.glob("*.v"):
        source.unlink()
    assert stage_twelve.stage(work, "coqchk") is False
    assert log[len(first):] == ["Compact12", "Final12"]
    second = list(log)
    for source in work.glob("*.v"):
        source.unlink()
    assert stage_twelve.stage(work) is True
    command = ("coqchk", "-silent", "-bytecode-compiler", "yes", "Final12")
    assert log[len(second):] == [("coqchk", command, work)]
    assert "Checked a clean finish in 723" in capsys.readouterr().out

    del log[:]
    plain = tmp_path / "plain"
    plain.mkdir()

    class Fixed:
        def __init__(self, prefix):
            pass

        def __enter__(self):
            return str(plain)

        def __exit__(self, *error):
            return False

    monkeypatch.setattr(check_twelve, "TemporaryDirectory", Fixed)
    check_twelve.main()
    assert sorted(log[:-1]) == sorted(second)
    assert [name for name in log[:-1] if name in stage_twelve.STOPS] == \
        [name for name in second if name in stage_twelve.STOPS]
    assert log[-1] == ("coqchk", command, plain)
    assert sorted(path.name for path in plain.glob("*.vo")) == sorted(path.name for path in work.glob("*.vo"))


def test_a_changed_compiled_file_is_refused(lab, tmp_path):
    work = tmp_path / "staged"
    stage_twelve.stage(work, "Compact12")
    (work / "G3.vo").write_text("another proof\n")
    with pytest.raises(ValueError, match="G3.vo differs from the recorded stage"):
        stage_twelve.stage(work, "coqchk")


def test_a_changed_table_is_refused(lab, tmp_path):
    _, grid = lab
    work = tmp_path / "staged"
    stage_twelve.stage(work, "Compact12")
    grid["cell"] = "(Some 2)"
    with pytest.raises(ValueError, match="SlipPool.v differs from the recorded stage"):
        stage_twelve.stage(work, "coqchk")


def test_an_unrecorded_or_missing_compiled_file_is_refused(lab, tmp_path):
    work = tmp_path / "staged"
    work.mkdir()
    (work / "Final12.vo").write_text("planted\n")
    with pytest.raises(ValueError, match="do not match the record"):
        stage_twelve.stage(work)
    (work / "Final12.vo").unlink()
    stage_twelve.stage(work, "Compact12")
    (work / "Split12.vo").unlink()
    with pytest.raises(ValueError, match="do not match the record"):
        stage_twelve.stage(work)


def test_a_stage_cannot_stop_inside_a_parallel_batch(lab, tmp_path):
    with pytest.raises(ValueError, match="Cannot stop before G3"):
        stage_twelve.stage(tmp_path / "staged", "G3")
    assert not (tmp_path / "staged").exists()


def test_the_patches_do_not_outlive_a_stage(lab, tmp_path):
    before = {name: getattr(check_twelve, name) for name in stage_twelve.PATCHED}
    stage_twelve.stage(tmp_path / "staged", "SlipPool")
    assert before == {name: getattr(check_twelve, name) for name in stage_twelve.PATCHED}


def test_staged_files_cannot_reach_sign_off(monkeypatch, tmp_path):
    monkeypatch.setenv(gate.TREE_TWELVE_STAGES, str(tmp_path))
    for mode, partition in (("replay", None), ("require", None), ("replay", "tree-11"), ("status", None)):
        with pytest.raises(ValueError, match="tree-12 progress job alone"):
            gate.check(gate.ROOT, gate.REVIEWS, mode, partition)
