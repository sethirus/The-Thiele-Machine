"""A matching CSV alone must never admit a wrong circuit."""
from pathlib import Path
import subprocess
import sys

import pytest

HERE = Path(__file__).resolve().parents[1] / "research/uncomputation"
sys.path.insert(0, str(HERE))
from replay_compiler import verify_logical


def test_compiler_fixture_replay_rejects_bad_controls(tmp_path):
    table = subprocess.check_output([sys.executable, str(HERE / "bench.py"),
                                     "--circuits", str(tmp_path)], text=True)
    assert table == (HERE / "measurements.csv").read_text()
    verify_logical(tmp_path, table)
    with pytest.raises(ValueError, match="missing measurements"):
        verify_logical(tmp_path, "\n".join(table.splitlines()[:-1]))
    with pytest.raises(ValueError, match="wrong depth"):
        verify_logical(tmp_path, table.replace(",179,165,", ",179,166,"))
    with pytest.raises(ValueError, match="wrong paid_lifts"):
        verify_logical(tmp_path, table.replace("search-M1,verified,8,1,", "search-M1,verified,8,0,"))
    path = tmp_path / "chain4-search-M1.qasm"
    source = path.read_text()
    path.write_text(source.replace("cx work[2],answer[0]", "cx work[0],answer[0]"))
    with pytest.raises(ValueError, match="wrong data, answer or scratch"):
        verify_logical(tmp_path, table)
    path.write_text(source + "x work[1];\n")
    with pytest.raises(ValueError, match="wrong data, answer or scratch"):
        verify_logical(tmp_path, table)
