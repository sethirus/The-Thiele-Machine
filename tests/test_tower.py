"""The tower's own tests, run with the rest of the suite."""

import sys
from pathlib import Path

TOWER = Path(__file__).resolve().parents[1] / "tower"
sys.path.insert(0, str(TOWER))

from tests_comments import Comments  # noqa: E402,F401
from tests_engine import EngineTests  # noqa: E402,F401
