"""Rebuild the Coq proofs named by 91b and demand one report per theorem."""
from pathlib import Path
import re
import subprocess
from tempfile import TemporaryDirectory

CHECKS = Path(__file__).resolve().parents[2] / "monograph/checks"
SOURCES = (
    "ch21_dephasing.v",
    "ch21_blank_supply.v",
    "quantum/vendor/spectral.v",
    "ch21_matrix_resolvent.v",
    "quantum/hermitian_resolvent.v",
    "ch21_dephasing_share.v",
    "ch21_tensor_layer.v",
    "ch21_dephasing_after_the_tick.v",
    "quantum/entropy_from_matrices.v",
)
REALS = {
    "ClassicalDedekindReals.sig_forall_dec",
    "ClassicalDedekindReals.sig_not_dec",
    "FunctionalExtensionality.functional_extensionality_dep",
    "Classical_Prop.classic",
}


def reports(output, count):
    blocks = re.split(r"^(Closed under the global context|Axioms:)$", output, flags=re.M)
    if blocks[0].strip() or len(blocks) != 1 + 2 * count:
        raise ValueError(f"Expected {count} assumption reports, got {len(blocks)//2}")
    for kind, body in zip(blocks[1::2], blocks[2::2]):
        if kind == "Closed under the global context":
            if body.strip():
                raise ValueError(f"Unexpected report text {body}")
            continue
        names = {line.split()[0].rstrip(":") for line in body.splitlines()
                 if line and not line[0].isspace()}
        if not names or names - REALS:
            raise ValueError(f"Unrecognized assumptions {names - REALS}")


def claims():
    row, = (line for line in (CHECKS / "proof_map.md").read_text().splitlines()
            if line.startswith("| 91b |"))
    refs = row.split("|")[6].strip().split("; ")
    result = {}
    for ref in refs:
        names, path = ref.removesuffix(")").split(" (checks/")
        if path in result or path not in SOURCES:
            raise ValueError(f"Unexpected source {path}")
        result[path] = names.split(", ")
    if set(result) != set(SOURCES) - {"quantum/vendor/spectral.v"}:
        raise ValueError("Incomplete Coq source list for 91b")
    return result


def main():
    wanted = claims()
    with TemporaryDirectory(prefix="memory-coq-") as tmp:
        for source in SOURCES:
            text = (CHECKS / source).read_text()
            # Keep the manuscript files intact. Ask also about both identities
            # used to convert the dial to the symmetric flip probability.
            if source == "ch21_dephasing_share.v":
                text += "\nPrint Assumptions share_identity.\nPrint Assumptions share_symmetric.\n"
            names = re.findall(r"^Print Assumptions ([\w.']+)\.$", text, re.M)
            missing = set(wanted.get(source, [])) - {n.split(".")[-1] for n in names}
            if missing:
                raise ValueError(f"{source} lacks reports for {sorted(missing)}")
            path = Path(tmp) / Path(source).name
            path.write_text(text)
            checked = subprocess.run(
                ["coqc", "-q", "-w", "-notation-overridden,-ambiguous-paths", path.name],
                cwd=tmp, stdout=subprocess.PIPE, text=True, check=True,
            )
            reports(checked.stdout, len(names))
            print(source, len(names), "reports", flush=True)
    print("Checked", sum(map(len, wanted.values())), "named results in 91b.")


if __name__ == "__main__":
    main()
