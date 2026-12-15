"""Rebuild the OR and parity bounds, separating real arithmetic from finite proofs."""
from pathlib import Path
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
SOURCES = {
    "UniversalCertificationCost": "coq/kernel/nfi/UniversalCertificationCost.v",
    "Profile": "research/frame/Profile.v",
           "ch22_or_stream": "monograph/checks/ch22_or_stream.v",
           "TwoSeats": "research/frame/TwoSeats.v"}
EXAMPLE = "monograph/checks/ch22_or_stream.py"
REALS = {"ClassicalDedekindReals.sig_forall_dec", "ClassicalDedekindReals.sig_not_dec",
         "FunctionalExtensionality.functional_extensionality_dep", "Classical_Prop.classic"}
ONE = ("ch22_or_stream.a_row_read_once_pays_to_say_whether_any_is_one",
       "ch22_or_stream.with_two_to_the_S_states",
       "ch22_or_stream.two_states_say_whether_the_ones_are_odd_for_nothing")
MANY = ("ch22_or_stream.RepeatedPass.repeated_scan_room_and_toll",)
FINITE = ("ch22_or_stream.RepeatedPass.three_bits_in_three_states",
          "ch22_or_stream.RepeatedPass.six_visits_have_unit_piles",
          "TwoSeats.four", "TwoSeats.at_most_one", "TwoSeats.product_is_power",
          "TwoSeats.repeated_lower", "TwoSeats.repeated_upper", "TwoSeats.exact_two",
          "Profile.one_column", "Profile.exact", "Profile.columns_spec",
          "Profile.sharp", "Profile.actual_passes", "Profile.exact_scan")
CLAIMS = {
    "L-T31": ONE,
    "L-T31b": MANY + FINITE,
    "SCAN": ONE + MANY + FINITE,
    "X:thiele_machine_math_spec:spec:or-stream": ONE,
    "X:thiele_machine_math_spec:spec:or-stream-reading": ONE,
}


def verify(output):
    # Check every theorem individually. The profile recurrence and the finite
    # examples must be closed even though they share a report with real analysis.
    blocks = []
    for line in output.splitlines():
        if line in ("Axioms:", "Closed under the global context"):
            blocks.append([line])
        elif not blocks or blocks[-1][0] != "Axioms:":
            raise ValueError(f"Unexpected output {line}")
        elif line and not line[0].isspace():
            blocks[-1].append(line.split()[0].rstrip(":"))
    expected = ONE + MANY + FINITE
    if len(blocks) != len(expected):
        raise ValueError("Missing or extra scan proof")
    for name, block in zip(expected, blocks):
        if name in FINITE:
            if block != ["Closed under the global context"]:
                raise ValueError(f"Open finite proof {name}")
        elif block[0] != "Axioms:" or sorted(block[1:]) != sorted(REALS):
            raise ValueError(f"Unexpected assumptions for {name}")
    return expected


def reports(room):
    (room / "Reports.v").write_text(
        "Require " + " ".join(SOURCES) + ".\n" +
        "".join(f"Print Assumptions {name}.\n" for name in ONE + MANY + FINITE))
    result = subprocess.run(["coqc", "-q", "Reports.v"], cwd=room,
                            check=True, text=True, stdout=subprocess.PIPE)
    return verify(result.stdout)


def check_examples(output):
    rows = output.splitlines()
    if rows[-2:] != ["sizes searched to the end: 17", "failures: 0"] or len(rows) != 19:
        raise ValueError("Incomplete OR search or failed example")
    for line, (w, n) in zip(rows, [(2, n) for n in range(1, 9)] + [(4, n) for n in range(1, 10)]):
        if not line.startswith(f"W={w}  n={n}  "):
            raise ValueError(f"Missing width {w}, length {n}")


def replay():
    with tempfile.TemporaryDirectory(prefix="scan-proofs-") as folder:
        room = Path(folder)
        for module, path in SOURCES.items():
            source = room / (module + ".v")
            source.write_bytes((ROOT / path).read_bytes())
            subprocess.run(["coqc", "-q", source.name], cwd=room, check=True,
                           stdout=subprocess.DEVNULL)
        checked = reports(room)
        subprocess.run(["coqchk", "-silent", *SOURCES], cwd=room, check=True)
        run = subprocess.run([sys.executable, str(ROOT / EXAMPLE)], cwd=room,
                             check=True, text=True, stdout=subprocess.PIPE)
        check_examples(run.stdout)
        return [key for key, proofs in CLAIMS.items() if proofs and set(proofs) <= set(checked)]


if __name__ == "__main__":
    print(*replay(), sep="\n")
