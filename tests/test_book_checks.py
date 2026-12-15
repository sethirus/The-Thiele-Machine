"""The book's own checks pass.

Each chapter of the monograph that counts something has a Python check that
tries every small case, and the shown claims have short formal proofs beside
them. Every check must report zero failures, and every proof must compile with
no assumption beyond the standard library's real numbers where it uses them.
"""
from __future__ import annotations

import re
import shutil
import subprocess
import sys
from pathlib import Path

import pytest

ROOT = Path(__file__).resolve().parents[1]
CHECKS = ROOT / "monograph" / "checks"
PYTHON_CHECKS = sorted(CHECKS.glob("*.py"))
PROOFS = sorted(CHECKS.glob("*.v"))
REAL_NUMBER_AXIOMS = {
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}


def test_there_are_checks() -> None:
    assert PYTHON_CHECKS and PROOFS


@pytest.mark.slow
@pytest.mark.parametrize("check", PYTHON_CHECKS, ids=lambda p: p.name)
def test_python_check_finds_no_failure(check: Path) -> None:
    out = subprocess.run([sys.executable, check.name], cwd=CHECKS, capture_output=True, text=True, timeout=280)
    assert out.returncode == 0, out.stderr[-2000:]
    counts = [int(n) for n in re.findall(r"failures: (\d+)", out.stdout)]
    assert counts and all(n == 0 for n in counts), out.stdout[-2000:]


@pytest.fixture(scope="session")
def book_minimal_library(tmp_path_factory: pytest.TempPathFactory) -> Path:
    """Build the two local imports of ch20_every_scale.v in dependency order."""
    if shutil.which("coqc") is None:
        pytest.skip("coqc not on PATH")
    library = tmp_path_factory.mktemp("book_minimal")
    for name in ("StepLaw.v", "Recurrence.v"):
        shutil.copyfile(ROOT / "minimal" / name, library / name)
        result = subprocess.run(
            ["coqc", "-Q", str(library), "Minimal", name], cwd=library,
            capture_output=True, text=True, timeout=60,
        )
        assert result.returncode == 0, result.stderr
    return library


@pytest.mark.coq
@pytest.mark.parametrize("proof", PROOFS, ids=lambda p: p.name)
def test_proof_compiles_closed(proof: Path, tmp_path: Path, book_minimal_library: Path) -> None:
    work = tmp_path / proof.name
    work.write_text(proof.read_text(encoding="utf-8"), encoding="utf-8")
    # The two Chapter 22 meters import the book's certification kernel
    # without a logical prefix. Build it in the same fresh room as the proof.
    if proof.name in {"ch22_toll.v", "ch22_tree_floors.v"}:
        source = ROOT / "coq/kernel/nfi/UniversalCertificationCost.v"
        shutil.copyfile(source, tmp_path / source.name)
        dependency = subprocess.run(["coqc", "-q", source.name], cwd=tmp_path,
                                    capture_output=True, text=True, timeout=60)
        assert dependency.returncode == 0, dependency.stderr
        assert "Closed under the global context" in dependency.stdout
        assert "Axioms:" not in dependency.stdout
    out = subprocess.run(["coqc", "-q", "-Q", str(book_minimal_library), "Minimal", work.name],
                         cwd=tmp_path,
                         capture_output=True, text=True, timeout=580)
    assert out.returncode == 0, (out.stdout + out.stderr)[-3000:]
    check_real_number_axioms(out.stdout)


def check_real_number_axioms(output: str) -> None:
    for block in output.split("Axioms:")[1:]:
        # An axiom prints as "name : type", or, when the type is long, as the
        # name alone on its line with " : type" indented on the next.
        names = set(re.findall(r"^([A-Za-z_][\w.']*)(?= :|\n[ \t]+:)", block, flags=re.M))
        assert names <= REAL_NUMBER_AXIOMS, sorted(names - REAL_NUMBER_AXIOMS)

@pytest.mark.coq
@pytest.mark.per_test_timeout(600)
def test_hermitian_resolvent(tmp_path: Path) -> None:
    if shutil.which("coqc") is None:
        pytest.skip("coqc not on PATH")
    # Coq 8.18 and Mathematical Components Analysis (forms) on Ubuntu 24.04.
    # Compile the pinned spectral theorem before the book's specialist instance.
    sources = (
        CHECKS / "quantum" / "vendor" / "spectral.v",
        CHECKS / "ch21_matrix_resolvent.v",
        CHECKS / "quantum" / "hermitian_resolvent.v",
        CHECKS / "ch21_dephasing_share.v",
        CHECKS / "ch21_tensor_layer.v",
        CHECKS / "ch21_dephasing_after_the_tick.v",
        CHECKS / "quantum" / "entropy_from_matrices.v",
    )
    for source in sources:
        shutil.copyfile(source, tmp_path / source.name)
        result = subprocess.run(
            ["coqc", "-w", "-notation-overridden,-ambiguous-paths", source.name],
            cwd=tmp_path, capture_output=True, text=True, timeout=300,
        )
        assert result.returncode == 0, (result.stdout + result.stderr)[-3000:]
        if source.name == "hermitian_resolvent.v":
            assert "Closed under the global context" in result.stdout
            assert "Axioms:" not in result.stdout
        check_real_number_axioms(result.stdout)
