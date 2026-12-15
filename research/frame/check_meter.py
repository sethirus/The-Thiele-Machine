"""Rebuild the two letter laws, the watcher's bound and the space for a wipe."""
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[2]
LOAD = ["-Q", "Kernel", "Kernel"]
SOURCES = {f"Kernel/{name}.v": f"coq/kernel/{folder}/{name}.v" for folder, names in (
    ("nfi", ("UniversalCertificationCost", "CommitmentVsErasure", "PermanentCertification")),
    ("foundation", ("AxCore", "AxMerge", "AxShadow", "AxProb", "AxInfinite")),
) for name in names}
LETTERS = "ch02_fixed_guess"
WATCH = "ch06_the_certainty_count"
PAIRS = "ch06_merged_or_moved"
WIPE = "ch23_wiping"
SOURCES.update({name + ".v": f"monograph/checks/{name}.v"
                for name in (LETTERS, WATCH, PAIRS, WIPE)})
EXAMPLES = {
    "monograph/checks/ch02_settles_once.py": "failures: 0 []",
    "monograph/checks/ch06_looking.py": "failures: 0",
    "monograph/checks/ch23_wiping.py": "failures: 0 []",
}


def proofs(module, names):
    return {module + "." + name for name in names.split()}


COMMON = proofs(LETTERS, "iid_cost optimal_iid_run logarithmic_total extra_bit overwrite_floor overwrite_fair")
COUNT = proofs(WATCH, """
    the_halving_rule_along_a_run the_split both_parts_are_not_negative the_count_by_end_states
    the_price_covered_what_was_destroyed two_starts_that_land_together_met_at_a_paid_step
    what_the_watcher_learned_is_a_fact_about_the_start the_watcher_s_split
    the_part_still_held_is_not_negative what_is_gone_was_destroyed what_is_gone_was_paid_for
    a_free_run_keeps_what_the_watcher_saw a_free_run_keeps_everything_the_watcher_learned
    watcher_bound""")
SCOPE = proofs(WATCH, "certain_start demon_halving_rule any_measure_price")
SPEC = "X:thiele_machine_math_spec:"
CLAIMS = {
    "L-9b": COMMON | proofs(LETTERS, "clocked_total"),
    "L-48c": COMMON | proofs(LETTERS, "overwrite_keeps_only_constants first_b_is_kept"),
    "L-27": COUNT | SCOPE | proofs(WATCH, "the_demon_s_watcher_learns_one_bit_and_the_machine_keeps_it")
            | {"Kernel.AxInfinite.ax_chain_rule", "Kernel.AxProb.ax_priced_loss_bits"},
    SPEC + "spec:certainty": COUNT,
    SPEC + "spec:looking-scope": COUNT | SCOPE,
    "L-116": proofs(WIPE, """a_wipe_lands_two_on_one a_wipe_clears_every_round clearing_takes_room
                            n_bits_take_n_blank_bits a_swap_clears_it""")
             | proofs(PAIRS, "pairs_fit_in_the_grid"),
}


def query():
    modules = [f[:-2].replace("/", ".") for f in SOURCES]
    return ("Require " + " ".join(modules) + ".\n" +
            "".join(f"Print Assumptions {name}.\n" for name in sorted(set.union(*CLAIMS.values()))))


# Finite counting and Boolean statements must remain assumption-free. The
# entropy and logarithm statements use Coq's standard classical real numbers.
PURE = (CLAIMS["L-116"] | proofs(LETTERS, "first_b_is_kept overwrite_keeps_only_constants") |
        proofs(WATCH, """a_free_run_keeps_what_the_watcher_saw any_measure_price demon_halving_rule
                         the_halving_rule_along_a_run two_starts_that_land_together_met_at_a_paid_step"""))
REALS = {"ClassicalDedekindReals.sig_forall_dec", "ClassicalDedekindReals.sig_not_dec",
         "Classical_Prop.classic", "FunctionalExtensionality.functional_extensionality_dep"}


def verify(output):
    names = sorted(set.union(*CLAIMS.values()))
    prelude, *blocks = re.split(r"(?m)^(?=Closed under the global context$|Axioms:$)", output)
    if prelude or len(names) != len(blocks):
        raise ValueError("Incomplete or unexpected meter reports")
    for name, block in zip(names, blocks, strict=True):
        if name in PURE:
            if block != "Closed under the global context\n":
                raise ValueError(f"Unexpected assumptions in {name}")
        else:
            found = [line.split()[0].rstrip(":") for line in block.splitlines()[1:]
                     if line and not line[0].isspace()]
            if not block.startswith("Axioms:\n") or sorted(found) != sorted(REALS):
                raise ValueError(f"Changed real-number assumptions in {name}")


def replay():
    with tempfile.TemporaryDirectory(prefix="meters-") as work:
        room = Path(work)
        (room / "Kernel").mkdir()
        for target, source in SOURCES.items():
            (room / target).write_bytes((ROOT / source).read_bytes())
            subprocess.run(["coqc", "-q", *LOAD, target], cwd=room,
                           check=True, stdout=subprocess.DEVNULL)
        (room / "Reports.v").write_text(query())
        verify(subprocess.check_output(["coqc", "-q", *LOAD, "Reports.v"], cwd=room, text=True))
        subprocess.run(["coqchk", "-silent", "-bytecode-compiler", "yes", *LOAD, "Reports"],
                       cwd=room, check=True)
        for example, expected in EXAMPLES.items():
            lines = subprocess.check_output([sys.executable, str(ROOT / example)],
                                            cwd=room, text=True).splitlines()
            if not lines or lines[-1] != expected:
                raise ValueError(f"Unexpected output from {example}")
    return sorted(CLAIMS)


if __name__ == "__main__":
    print(*replay(), sep="\n")
